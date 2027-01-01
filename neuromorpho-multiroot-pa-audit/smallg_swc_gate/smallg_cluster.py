"""Zero-dependency (pure Python stdlib) small-G unbalanced cluster statistical inference engine.

Implements:
  1. Cluster-equal WLS-CR1 (w_i = 1 / n_g, algebraically equivalent to one-sample t_{G-1}
     for intercept-only models, and cluster-equal WLS for covariate-adjusted models).
  2. Exact sign-flip permutation test on cluster means (exact 2^{G-1} for G <= 16,
     deterministic Monte Carlo fallback for G > 16, plus G <= 4 power-floor guard).
  3. Cell-weighted OLS with CR2 bias-reduced linearization and exact Bell-McCaffrey
     Satterthwaite degrees of freedom (df_BM), using O(n_g * k^2) thin-QR rank-k
     Moore-Penrose inverse square root (exact to machine precision, scales to large n_g
     without forming n_g x n_g matrices), following Bell & McCaffrey (2002) and
     Pustejovsky & Tipton (2018).
  4. Null-imposed Wild Cluster Bootstrap-t (WCB-t) with exact Rademacher enumeration
     (G <= 14) and Webb 6-point weights, including test-inversion confidence intervals.

Zero external dependencies: pure Python 3 stdlib (math, random, typing).
"""

from __future__ import annotations

import math
import random
from typing import Any, Dict, List, Optional, Sequence, Tuple

WEBB_6_POINTS: Tuple[float, ...] = (
    -math.sqrt(1.5),
    -1.0,
    -math.sqrt(0.5),
    math.sqrt(0.5),
    1.0,
    math.sqrt(1.5),
)


# ---------------------------------------------------------------------------
# Pure-stdlib Student-t survival function & quantile (exact for fractional df)
# ---------------------------------------------------------------------------

def _betacf(a: float, b: float, x: float) -> float:
    """Continued fraction for regularized incomplete beta I_x(a, b) via Lentz's method."""
    max_iter = 200
    eps = 3.0e-14
    fpmin = 1.0e-300
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, max_iter + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < eps:
            break
    return h


def _betainc(a: float, b: float, x: float) -> float:
    """Regularized incomplete beta function I_x(a, b) for 0 <= x <= 1."""
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    log_bt = (
        math.lgamma(a + b)
        - math.lgamma(a)
        - math.lgamma(b)
        + a * math.log(x)
        + b * math.log(1.0 - x)
    )
    bt = math.exp(log_bt)
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def student_t_two_sided_p(t_stat: float, df: float) -> float:
    """Exact two-sided p-value P(|T_df| >= |t_stat|) for real df > 0."""
    if not math.isfinite(t_stat):
        return 0.0
    if df <= 0.0 or not math.isfinite(df):
        return float("nan")
    t2 = t_stat * t_stat
    x = df / (df + t2)
    p = _betainc(0.5 * df, 0.5, x)
    return min(1.0, max(0.0, p))


def student_t_crit(alpha: float, df: float) -> float:
    """Positive two-sided critical value t_{1 - alpha/2, df} via bisection."""
    if not (0.0 < alpha < 1.0) or df <= 0.0 or not math.isfinite(df):
        raise ValueError(f"Invalid alpha={alpha} or df={df}")
    lo = 0.0
    hi = 1.0
    while student_t_two_sided_p(hi, df) > alpha and hi < 1e9:
        hi *= 2.0
    for _ in range(72):
        mid = 0.5 * (lo + hi)
        if student_t_two_sided_p(mid, df) > alpha:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ---------------------------------------------------------------------------
# Small dense linear algebra (pure stdlib; matrices are tiny k x k)
# ---------------------------------------------------------------------------

def _mat_mul(A: List[List[float]], B: List[List[float]]) -> List[List[float]]:
    m, p, n = len(A), len(B), len(B[0])
    out = [[0.0] * n for _ in range(m)]
    for i in range(m):
        ai = A[i]
        oi = out[i]
        for k in range(p):
            aik = ai[k]
            if aik == 0.0:
                continue
            bk = B[k]
            for j in range(n):
                oi[j] += aik * bk[j]
    return out


def _mat_vec(A: List[List[float]], v: Sequence[float]) -> List[float]:
    return [sum(a * x for a, x in zip(row, v)) for row in A]


def _jacobi_eigh(A_in: List[List[float]], tol: float = 1e-14, max_sweeps: int = 80) -> Tuple[List[float], List[List[float]]]:
    """Symmetric eigendecomposition for small r x r matrix via cyclic Jacobi."""
    n = len(A_in)
    if n == 0:
        return [], []
    if n == 1:
        return [float(A_in[0][0])], [[1.0]]
    A = [[0.5 * (A_in[i][j] + A_in[j][i]) for j in range(n)] for i in range(n)]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]

    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = abs(A[p][q])
                if apq > max_off:
                    max_off = apq
        if max_off <= tol:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) <= tol:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau)
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c

                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(n):
                    if r == p or r == q:
                        continue
                    arp = A[r][p]
                    arq = A[r][q]
                    A[r][p] = c * arp - s * arq
                    A[p][r] = A[r][p]
                    A[r][q] = s * arp + c * arq
                    A[q][r] = A[r][q]
                for r in range(n):
                    vrp = V[r][p]
                    vrq = V[r][q]
                    V[r][p] = c * vrp - s * vrq
                    V[r][q] = s * vrp + c * vrq

    eigvals = [A[i][i] for i in range(n)]
    return eigvals, V


def _sym_pinv(A: List[List[float]], tol: float = 1e-12) -> List[List[float]]:
    """Moore-Penrose pseudoinverse of symmetric k x k matrix."""
    eigvals, V = _jacobi_eigh(A)
    k = len(eigvals)
    out = [[0.0] * k for _ in range(k)]
    for m in range(k):
        lam = eigvals[m]
        if abs(lam) <= tol:
            continue
        inv_l = 1.0 / lam
        for i in range(k):
            vim = V[i][m] * inv_l
            for j in range(k):
                out[i][j] += vim * V[j][m]
    return out


def _thin_qr_cols(Xg: List[List[float]], tol: float = 1e-12) -> Tuple[List[List[float]], List[List[float]]]:
    """Modified Gram-Schmidt thin QR of n_g x k matrix Xg -> Q (r x n_g rows as cols), R (r x k)."""
    ng = len(Xg)
    k = len(Xg[0])
    # Work with column vectors of length ng
    cols = [[Xg[i][j] for i in range(ng)] for j in range(k)]
    Q_cols: List[List[float]] = []
    R_rows: List[List[float]] = []

    for j in range(k):
        v = list(cols[j])
        r_col = [0.0] * len(Q_cols)
        for idx, q in enumerate(Q_cols):
            proj = sum(qi * vi for qi, vi in zip(q, v))
            r_col[idx] = proj
            for i in range(ng):
                v[i] -= proj * q[i]
        # Re-orthogonalize once for numerical stability
        for idx, q in enumerate(Q_cols):
            proj2 = sum(qi * vi for qi, vi in zip(q, v))
            r_col[idx] += proj2
            for i in range(ng):
                v[i] -= proj2 * q[i]
        norm_v = math.sqrt(sum(vi * vi for vi in v))
        if norm_v > tol:
            q_new = [vi / norm_v for vi in v]
            Q_cols.append(q_new)
            for idx in range(len(R_rows)):
                R_rows[idx][j] = r_col[idx]
            new_r = [0.0] * k
            new_r[j] = norm_v
            R_rows.append(new_r)
        else:
            for idx in range(len(R_rows)):
                R_rows[idx][j] = r_col[idx]
    return Q_cols, R_rows


# ---------------------------------------------------------------------------
# Data preparation & balance diagnostics
# ---------------------------------------------------------------------------

def _prepare_clusters(
    y: Sequence[float],
    clusters: Sequence[Any],
    X: Optional[Sequence[Sequence[float]]] = None,
) -> Tuple[List[float], List[List[float]], List[Any], List[List[int]]]:
    y_list = [float(v) for v in y]
    n = len(y_list)
    if n == 0:
        raise ValueError("y must be non-empty")
    if not all(math.isfinite(v) for v in y_list):
        raise ValueError("y contains non-finite values")
    c_list = list(clusters)
    if len(c_list) != n:
        raise ValueError(f"len(clusters)={len(c_list)} != len(y)={n}")

    if X is None:
        X_mat = [[1.0] for _ in range(n)]
    else:
        X_mat = [[float(val) for val in row] for row in X]
        if len(X_mat) != n:
            raise ValueError(f"X rows {len(X_mat)} != len(y)={n}")
        k = len(X_mat[0])
        if k == 0 or any(len(row) != k for row in X_mat):
            raise ValueError("X must be a non-empty rectangular matrix")
        if not all(math.isfinite(val) for row in X_mat for val in row):
            raise ValueError("X contains non-finite values")

    seen: Dict[Any, int] = {}
    labels: List[Any] = []
    group_indices: List[List[int]] = []
    for i, cid in enumerate(c_list):
        if cid not in seen:
            seen[cid] = len(labels)
            labels.append(cid)
            group_indices.append([])
        group_indices[seen[cid]].append(i)
    return y_list, X_mat, labels, group_indices


def cluster_balance_diagnostics(clusters: Sequence[Any]) -> Dict[str, Any]:
    """Compute cluster count G, total N, max share, HHI, and Kish effective N_eff."""
    c_list = list(clusters)
    n = len(c_list)
    if n == 0:
        raise ValueError("clusters must be non-empty")
    counts: Dict[Any, int] = {}
    for cid in c_list:
        counts[cid] = counts.get(cid, 0) + 1
    sizes = sorted(counts.values(), reverse=True)
    hhi = sum((s / float(n)) ** 2 for s in sizes)
    kish_neff = (1.0 / hhi) if hhi > 0.0 else 0.0
    return {
        "G": len(sizes),
        "N": n,
        "sizes_desc": sizes,
        "max_cluster_share": sizes[0] / float(n),
        "hhi": hhi,
        "kish_neff": kish_neff,
    }


# ---------------------------------------------------------------------------
# 1. Cluster-equal WLS-CR1 (w_i = 1 / n_g)
# ---------------------------------------------------------------------------

def wls_cluster_equal(
    y: Sequence[float],
    clusters: Sequence[Any],
    X: Optional[Sequence[Sequence[float]]] = None,
    contrast_index: int = 0,
    alphas: Tuple[float, ...] = (0.05, 0.025),
) -> Dict[str, Any]:
    """Cluster-equal WLS-CR1 (w_i = 1 / n_{g(i)}) with t_{G-1} inference."""
    y_list, X_mat, labels, group_indices = _prepare_clusters(y, clusters, X)
    N = len(y_list)
    k = len(X_mat[0])
    G = len(group_indices)
    if G < 2:
        raise ValueError(f"Need at least G>=2 clusters for cluster inference, got G={G}")
    if not (0 <= contrast_index < k):
        raise ValueError(f"contrast_index {contrast_index} out of range [0, {k})")

    w = [0.0] * N
    cluster_means: List[float] = []
    for idxs in group_indices:
        inv_n = 1.0 / float(len(idxs))
        for i in idxs:
            w[i] = inv_n
        cluster_means.append(sum(y_list[i] for i in idxs) * inv_n)

    XtWX = [[0.0] * k for _ in range(k)]
    XtWy = [0.0] * k
    for i in range(N):
        wi = w[i]
        xi = X_mat[i]
        yi = y_list[i]
        for a in range(k):
            wa = wi * xi[a]
            XtWy[a] += wa * yi
            for b in range(k):
                XtWX[a][b] += wa * xi[b]

    bread = _sym_pinv(XtWX)
    beta = _mat_vec(bread, XtWy)
    resid = [y_list[i] - sum(X_mat[i][a] * beta[a] for a in range(k)) for i in range(N)]

    meat = [[0.0] * k for _ in range(k)]
    for idxs in group_indices:
        sg = [0.0] * k
        for i in idxs:
            wr = w[i] * resid[i]
            xi = X_mat[i]
            for a in range(k):
                sg[a] += xi[a] * wr
        for a in range(k):
            for b in range(k):
                meat[a][b] += sg[a] * sg[b]

    scale = float(G) / float(G - 1)
    vcov = _mat_mul(_mat_mul(bread, meat), bread)
    var_est = max(scale * vcov[contrast_index][contrast_index], 0.0)
    est = beta[contrast_index]
    se = math.sqrt(var_est)
    df = G - 1
    if se == 0.0:
        t_stat = 0.0 if est == 0.0 else math.copysign(math.inf, est)
        p_val = 1.0 if est == 0.0 else 0.0
    else:
        t_stat = est / se
        p_val = student_t_two_sided_p(t_stat, float(df))

    cis: Dict[str, List[float]] = {}
    for a in alphas:
        crit = student_t_crit(a, float(df))
        cis[f"{(1.0 - a) * 100:.1f}%"] = [est - crit * se, est + crit * se]

    return {
        "estimand": "cluster_equal_wls",
        "G": G,
        "N": N,
        "k": k,
        "contrast_index": contrast_index,
        "estimate": est,
        "se": se,
        "t_stat": t_stat,
        "df": df,
        "p_value": p_val,
        "cis": cis,
        "cluster_means": cluster_means,
        "cluster_labels": [str(lbl) for lbl in labels],
    }


# ---------------------------------------------------------------------------
# 2. Exact sign-flip permutation test on cluster means
# ---------------------------------------------------------------------------

def exact_sign_flip_permutation(
    cluster_means: Sequence[float],
    mu0: float = 0.0,
    exact_max_g: int = 16,
    n_mc: int = 10000,
    seed: int = 20261223,
    tol: float = 1e-12,
) -> Dict[str, Any]:
    """Two-sided exact sign-flip permutation test on cluster means."""
    cm = [float(v) for v in cluster_means]
    G = len(cm)
    if G < 1:
        raise ValueError("cluster_means must be non-empty")
    d = [v - float(mu0) for v in cm]
    obs_sum = abs(sum(d))
    min_p = 1.0 / float(1 << (G - 1)) if G <= 50 else 0.0

    if G <= exact_max_g:
        # Fix first sign = +1; iterate over remaining G-1 bits
        n_half = 1 << (G - 1)
        count = 0
        d0 = d[0]
        rest = d[1:]
        for mask in range(n_half):
            s = d0
            for j in range(G - 1):
                if (mask >> j) & 1:
                    s += rest[j]
                else:
                    s -= rest[j]
            if abs(s) >= obs_sum - tol:
                count += 1
        p_val = float(count) / float(n_half)
        mode = "exact"
        n_eval = n_half
    else:
        rng = random.Random(seed)
        count = 0
        for _ in range(n_mc):
            s = 0.0
            for dj in d:
                s += dj if rng.getrandbits(1) else -dj
            if abs(s) >= obs_sum - tol:
                count += 1
        p_val = float(count + 1) / float(n_mc + 1)
        mode = "monte_carlo"
        n_eval = n_mc

    power_insufficient = G <= 4
    warning = None
    if power_insufficient:
        warning = (
            f"Power insufficient for G={G}: minimum achievable two-sided exact "
            f"sign-flip p-value is {min_p:.4f} (cannot reach alpha=0.05)."
        )
    elif min_p > 0.025:
        warning = (
            f"Discrete granularity note for G={G}: minimum two-sided exact p={min_p:.4f} "
            f"cannot reject at Bonferroni alpha=0.025."
        )

    return {
        "method": "exact_sign_flip_permutation",
        "mode": mode,
        "G": G,
        "n_evaluations": n_eval,
        "observed_mean": sum(cm) / float(G),
        "mu0": float(mu0),
        "p_value": p_val,
        "min_achievable_p": min_p,
        "power_insufficient_g_le_4": power_insufficient,
        "can_reject_alpha_05": bool(min_p <= 0.05),
        "can_reject_alpha_025": bool(min_p <= 0.025),
        "warning": warning,
    }


# ---------------------------------------------------------------------------
# 3. Cell-weighted OLS with CR2 (BRL) + Exact Bell-McCaffrey df_BM (O(N k^2))
# ---------------------------------------------------------------------------

def cr2_bell_mccaffrey_ols(
    y: Sequence[float],
    clusters: Sequence[Any],
    X: Optional[Sequence[Sequence[float]]] = None,
    contrast_index: int = 0,
    alphas: Tuple[float, ...] = (0.05, 0.025),
    eig_tol: float = 1e-12,
) -> Dict[str, Any]:
    """Cell-weighted OLS with CR2 (BRL) variance and exact Bell-McCaffrey df_BM.

    Exploits rank(H_gg) <= k via thin QR: X_g = Q_g R_g, S_g = R_g M_X R_g^T (r x r),
    diagonalizing S_g = W_g diag(mu) W_g^T so A_g z = z + V_g diag(alpha - 1) V_g^T z
    with V_g = Q_g W_g and alpha_j = (1 - mu_j)^{-1/2} if (1 - mu_j) > eig_tol else 0.
    Exact to machine precision with O(n_g k^2 + k^3) cost per cluster.
    """
    y_list, X_mat, _, group_indices = _prepare_clusters(y, clusters, X)
    N = len(y_list)
    k = len(X_mat[0])
    G = len(group_indices)
    if G < 2:
        raise ValueError(f"Need at least G>=2 clusters for CR2 inference, got G={G}")
    if not (0 <= contrast_index < k):
        raise ValueError(f"contrast_index {contrast_index} out of range [0, {k})")

    XtX = [[0.0] * k for _ in range(k)]
    Xty = [0.0] * k
    for i in range(N):
        xi = X_mat[i]
        yi = y_list[i]
        for a in range(k):
            xai = xi[a]
            Xty[a] += xai * yi
            for b in range(k):
                XtX[a][b] += xai * xi[b]

    M_X = _sym_pinv(XtX)
    beta = _mat_vec(M_X, Xty)
    resid = [y_list[i] - sum(X_mat[i][a] * beta[a] for a in range(k)) for i in range(N)]

    c = [0.0] * k
    c[contrast_index] = 1.0
    M_c = _mat_vec(M_X, c)

    meat_cr2 = [[0.0] * k for _ in range(k)]
    meat_cr1 = [[0.0] * k for _ in range(k)]
    Q_vectors: List[List[float]] = []
    singular_clusters = 0

    for idxs in group_indices:
        ng = len(idxs)
        Xg = [X_mat[i] for i in idxs]
        eg = [resid[i] for i in idxs]

        # Naive CR1 score (diagnostic only)
        sg1 = [sum(Xg[t][a] * eg[t] for t in range(ng)) for a in range(k)]
        for a in range(k):
            for b in range(k):
                meat_cr1[a][b] += sg1[a] * sg1[b]

        # Thin QR of Xg -> Q_cols (r vectors of len ng), R_rows (r x k)
        Q_cols, R_rows = _thin_qr_cols(Xg, tol=eig_tol)
        r = len(Q_cols)

        if r > 0:
            # S_g = R_g M_X R_g^T (r x r)
            RM = _mat_mul(R_rows, M_X)
            Sg = [[0.0] * r for _ in range(r)]
            for a in range(r):
                for b in range(r):
                    Sg[a][b] = sum(RM[a][m] * R_rows[b][m] for m in range(k))
            mu_vals, W_mat = _jacobi_eigh(Sg)

            # Build V_cols = Q_g W_g (r orthonormal vectors of len ng)
            V_cols: List[List[float]] = []
            factors: List[float] = []
            cluster_singular = False
            for j in range(r):
                lam = 1.0 - mu_vals[j]
                if lam <= eig_tol:
                    cluster_singular = True
                    alpha_j = 0.0
                else:
                    alpha_j = 1.0 / math.sqrt(lam)
                factors.append(alpha_j - 1.0)
                vj = [0.0] * ng
                for m in range(r):
                    wmj = W_mat[m][j]
                    qm = Q_cols[m]
                    for t in range(ng):
                        vj[t] += qm[t] * wmj
                V_cols.append(vj)
            if cluster_singular:
                singular_clusters += 1

            def _apply_Ag(z: List[float]) -> List[float]:
                out = list(z)
                for vj, fac in zip(V_cols, factors):
                    dot = sum(vjt * zt for vjt, zt in zip(vj, z))
                    coeff = fac * dot
                    for t in range(ng):
                        out[t] += coeff * vj[t]
                return out
        else:
            def _apply_Ag(z: List[float]) -> List[float]:
                return list(z)

        Ag_eg = _apply_Ag(eg)
        sg2 = [sum(Xg[t][a] * Ag_eg[t] for t in range(ng)) for a in range(k)]
        for a in range(k):
            for b in range(k):
                meat_cr2[a][b] += sg2[a] * sg2[b]

        # Bell-McCaffrey vector p_g = scatter(v_g, g) - X M_X (X_g^T v_g)
        Xg_Mc = [sum(Xg[t][a] * M_c[a] for a in range(k)) for t in range(ng)]
        vg = _apply_Ag(Xg_Mc)
        Xgt_vg = [sum(Xg[t][a] * vg[t] for t in range(ng)) for a in range(k)]
        MX_Xgt_vg = _mat_vec(M_X, Xgt_vg)
        pg = [-sum(X_mat[i][a] * MX_Xgt_vg[a] for a in range(k)) for i in range(N)]
        for t, orig_i in enumerate(idxs):
            pg[orig_i] += vg[t]
        Q_vectors.append(pg)

    V_cr2 = _mat_mul(_mat_mul(M_X, meat_cr2), M_X)
    scale_cr1 = float(G) / float(G - 1)
    V_cr1 = _mat_mul(_mat_mul(M_X, meat_cr1), M_X)

    # Gram matrix P = Q^T Q (G x G)
    tr_P = 0.0
    frob_sq = 0.0
    for g in range(G):
        pg = Q_vectors[g]
        diag_gg = sum(val * val for val in pg)
        tr_P += diag_gg
        frob_sq += diag_gg * diag_gg
        for h in range(g + 1, G):
            ph = Q_vectors[h]
            off = sum(a * b for a, b in zip(pg, ph))
            frob_sq += 2.0 * off * off

    df_bm = (tr_P * tr_P) / frob_sq if frob_sq > 0.0 else float("nan")

    est = beta[contrast_index]
    se_cr2 = math.sqrt(max(V_cr2[contrast_index][contrast_index], 0.0))
    se_cr1 = math.sqrt(max(scale_cr1 * V_cr1[contrast_index][contrast_index], 0.0))

    if se_cr2 == 0.0 or not math.isfinite(df_bm) or df_bm <= 0.0:
        t_cr2 = 0.0 if est == 0.0 else math.copysign(math.inf, est)
        p_cr2 = 1.0 if est == 0.0 else 0.0
    else:
        t_cr2 = est / se_cr2
        p_cr2 = student_t_two_sided_p(t_cr2, df_bm)

    if se_cr1 == 0.0:
        t_cr1 = 0.0 if est == 0.0 else math.copysign(math.inf, est)
        p_cr1 = 1.0 if est == 0.0 else 0.0
    else:
        t_cr1 = est / se_cr1
        p_cr1 = student_t_two_sided_p(t_cr1, float(G - 1))

    cis: Dict[str, List[float]] = {}
    if math.isfinite(df_bm) and df_bm > 0.0:
        for a in alphas:
            crit = student_t_crit(a, df_bm)
            cis[f"{(1.0 - a) * 100:.1f}%"] = [est - crit * se_cr2, est + crit * se_cr2]

    warnings: List[str] = []
    if math.isfinite(df_bm) and df_bm < 4.0:
        warnings.append(
            f"df_BM={df_bm:.3f} < 4.0: Satterthwaite t approximation is conservative/unreliable; "
            "prefer cluster-equal WLS-CR1 (t_{G-1}) or Webb WCB-t for primary inference."
        )
    if singular_clusters > 0:
        warnings.append(
            f"{singular_clusters} cluster(s) had singular I - H_gg (eigenvalue <= {eig_tol}); "
            "Moore-Penrose pseudoinverse square root applied."
        )

    return {
        "estimand": "cell_weighted_ols",
        "G": G,
        "N": N,
        "k": k,
        "contrast_index": contrast_index,
        "estimate": est,
        "se_cr2": se_cr2,
        "t_cr2": t_cr2,
        "df_bm": df_bm,
        "p_cr2_bm": p_cr2,
        "cis_cr2_bm": cis,
        "df_bm_lt_4_warning": bool(math.isfinite(df_bm) and df_bm < 4.0),
        "singular_cluster_count": singular_clusters,
        "diagnostic_naive_cr1_do_not_use_as_primary": {
            "se_cr1": se_cr1,
            "t_cr1": t_cr1,
            "df_naive": G - 1,
            "p_cr1_naive": p_cr1,
        },
        "warnings": warnings,
    }


# ---------------------------------------------------------------------------
# 4. Wild Cluster Bootstrap-t (Rademacher exact + Webb 6-point + CI inversion)
# ---------------------------------------------------------------------------

def _wcb_cluster_mean_p_at_mu0(
    cm: List[float],
    mu0: float,
    V: List[List[float]],
    exact: bool,
    tol: float = 1e-12,
) -> float:
    G = len(cm)
    d = [v - mu0 for v in cm]
    mean_d = sum(d) / float(G)
    ss_d = sum((v - mean_d) ** 2 for v in d)
    if ss_d <= 0.0:
        t_obs = 0.0 if abs(mean_d) <= tol else math.inf
    else:
        se_d = math.sqrt((ss_d / float(G - 1)) / float(G))
        t_obs = abs(mean_d / se_d)

    inv_G = 1.0 / float(G)
    inv_Gm1 = 1.0 / float(G - 1)
    count = 0
    for row in V:
        s1 = 0.0
        s2 = 0.0
        for wj, dj in zip(row, d):
            val = wj * dj
            s1 += val
            s2 += val * val
        m_star = s1 * inv_G
        var_star = (s2 - G * m_star * m_star) * inv_Gm1
        if var_star <= 1e-30:
            t_star = 0.0 if abs(m_star) <= tol else math.inf
        else:
            t_star = abs(m_star) / math.sqrt(var_star * inv_G)
        if t_star >= t_obs - tol:
            count += 1

    if exact:
        return float(count) / float(len(V))
    return float(count + 1) / float(len(V) + 1)


def _invert_wcb_ci(
    cm: List[float],
    V: List[List[float]],
    exact: bool,
    alpha: float,
    se_init: float,
) -> Optional[List[float]]:
    G = len(cm)
    est = sum(cm) / float(G)
    if exact and (1.0 / float(len(V))) > alpha:
        return None
    if se_init <= 0.0:
        return [est, est]

    mult = max(4.0, student_t_crit(alpha, float(max(G - 1, 1))) * 1.5)
    lo_bound = est - mult * se_init
    hi_bound = est + mult * se_init
    for _ in range(12):
        if _wcb_cluster_mean_p_at_mu0(cm, lo_bound, V, exact) < alpha:
            break
        mult *= 2.0
        lo_bound = est - mult * se_init
    for _ in range(12):
        if _wcb_cluster_mean_p_at_mu0(cm, hi_bound, V, exact) < alpha:
            break
        mult *= 2.0
        hi_bound = est + mult * se_init

    if (
        _wcb_cluster_mean_p_at_mu0(cm, lo_bound, V, exact) >= alpha
        or _wcb_cluster_mean_p_at_mu0(cm, hi_bound, V, exact) >= alpha
    ):
        return None

    def _bisect_side(inside: float, outside: float) -> float:
        a, b = inside, outside
        for _ in range(48):
            mid = 0.5 * (a + b)
            if _wcb_cluster_mean_p_at_mu0(cm, mid, V, exact) > alpha:
                a = mid
            else:
                b = mid
        return 0.5 * (a + b)

    return [_bisect_side(est, lo_bound), _bisect_side(est, hi_bound)]


def wild_cluster_bootstrap_t(
    cluster_means: Sequence[float],
    mu0: float = 0.0,
    weights: str = "webb",
    B: int = 999,
    seed: int = 20261223,
    alphas: Tuple[float, ...] = (0.05, 0.025),
    exact_rademacher_max_g: int = 14,
) -> Dict[str, Any]:
    """Null-imposed Wild Cluster Bootstrap-t on cluster means with CI inversion."""
    cm = [float(v) for v in cluster_means]
    G = len(cm)
    if G < 2:
        raise ValueError(f"Need G>=2 clusters for WCB-t, got G={G}")

    w_key = weights.lower().strip()
    rng = random.Random(seed)
    V: List[List[float]] = []
    if w_key == "rademacher":
        if G <= exact_rademacher_max_g:
            n_half = 1 << (G - 1)
            for mask in range(n_half):
                row = [1.0]
                for j in range(G - 1):
                    row.append(1.0 if ((mask >> j) & 1) else -1.0)
                V.append(row)
            exact = True
            mode = "exact_rademacher"
        else:
            for _ in range(B):
                V.append([1.0 if rng.getrandbits(1) else -1.0 for _ in range(G)])
            exact = False
            mode = "mc_rademacher"
    elif w_key == "webb":
        for _ in range(B):
            V.append([WEBB_6_POINTS[rng.randrange(6)] for _ in range(G)])
        exact = False
        mode = "mc_webb_6pt"
    else:
        raise ValueError(f"Unsupported weights={weights!r}; use 'rademacher' or 'webb'")

    p_val = _wcb_cluster_mean_p_at_mu0(cm, float(mu0), V, exact=exact)
    est = sum(cm) / float(G)
    ss = sum((v - est) ** 2 for v in cm)
    se_init = math.sqrt((ss / float(G - 1)) / float(G)) if ss > 0.0 else 0.0

    cis: Dict[str, Optional[List[float]]] = {}
    for a in alphas:
        cis[f"{(1.0 - a) * 100:.1f}%"] = _invert_wcb_ci(cm, V, exact=exact, alpha=a, se_init=se_init)

    return {
        "method": f"wcb_t_{w_key}",
        "mode": mode,
        "G": G,
        "n_draws": len(V),
        "estimate": est,
        "mu0": float(mu0),
        "p_value": p_val,
        "cis": cis,
    }


def run_smallg_audit(
    y: Sequence[float],
    clusters: Sequence[Any],
    x_covariate: Optional[Sequence[float]] = None,
    covariate_name: str = "x",
    alphas: Tuple[float, ...] = (0.05, 0.025),
    B_webb: int = 999,
    seed: int = 20261223,
) -> Dict[str, Any]:
    """Run full anti-estimand-mismatch small-G cluster audit."""
    diag = cluster_balance_diagnostics(clusters)
    wls_int = wls_cluster_equal(y, clusters, X=None, contrast_index=0, alphas=alphas)
    cm = wls_int["cluster_means"]
    perm = exact_sign_flip_permutation(cm, mu0=0.0, seed=seed)
    wcb_rad = wild_cluster_bootstrap_t(cm, weights="rademacher", B=B_webb, seed=seed, alphas=alphas)
    wcb_webb = wild_cluster_bootstrap_t(cm, weights="webb", B=B_webb, seed=seed, alphas=alphas)
    cr2_int = cr2_bell_mccaffrey_ols(y, clusters, X=None, contrast_index=0, alphas=alphas)

    covariate_section: Optional[Dict[str, Any]] = None
    if x_covariate is not None:
        x_list = [float(v) for v in x_covariate]
        if len(x_list) != diag["N"]:
            raise ValueError(f"len(x_covariate)={len(x_list)} != N={diag['N']}")
        X_cov = [[1.0, xv] for xv in x_list]
        covariate_section = {
            "covariate_name": covariate_name,
            "primary_cluster_equal_wls_intercept": wls_cluster_equal(
                y, clusters, X=X_cov, contrast_index=0, alphas=alphas
            ),
            "secondary_cell_weighted_cr2_intercept": cr2_bell_mccaffrey_ols(
                y, clusters, X=X_cov, contrast_index=0, alphas=alphas
            ),
            "secondary_cell_weighted_cr2_slope": cr2_bell_mccaffrey_ols(
                y, clusters, X=X_cov, contrast_index=1, alphas=alphas
            ),
        }

    warnings: List[str] = []
    if diag["kish_neff"] < 0.5 * diag["G"]:
        warnings.append(
            f"Severe cluster imbalance: G={diag['G']} but Kish N_eff={diag['kish_neff']:.3f} "
            f"(HHI={diag['hhi']:.4f}, max_share={diag['max_cluster_share']:.3f}). "
            "Do not present cell-weighted CR1 alongside cluster-equal p_perm."
        )
    if perm["warning"]:
        warnings.append(perm["warning"])
    warnings.extend(cr2_int["warnings"])

    return {
        "schema_version": "smallg-audit-1.0",
        "diagnostics": diag,
        "primary_cluster_equal": {
            "wls_cr1_t": wls_int,
            "exact_sign_flip": perm,
            "wcb_t_rademacher": wcb_rad,
            "wcb_t_webb": wcb_webb,
        },
        "secondary_cell_weighted": {
            "cr2_bell_mccaffrey": cr2_int,
        },
        "covariate_adjusted": covariate_section,
        "warnings": warnings,
    }
