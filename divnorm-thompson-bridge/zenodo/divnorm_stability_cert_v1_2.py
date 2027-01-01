#!/usr/bin/env python3
"""Zero-dependency hardened stability certifier (v1.2) for discrete-time Carandini-Heeger divisive normalization.

Operator on R_{>0}^n:
    F_i(x) = b_i / (sigma_i + sum_j V_{ij} x_j^p),  b > 0, sigma > 0, V >= 0, p > 0.

Upgrades over v1.1 (divnorm_stability_cert.py):
1. Strict finite/positive input validation (rejects NaN/Inf/bool in b, sigma, V, p, tol; requires tol > 0,
   max_sandwich_iters >= 0; guards pq_FL == 0.0 in step-bound logarithm).
2. Underflow-immune Tarjan-SCC Frobenius-Collatz-Wielandt two-sided spectral radius bounds:
   Decomposes any reducible or nilpotent A >= 0 into strongly connected components (O(n^2) iterative
   Tarjan), returning exact diagonal entries on 1x1 SCCs (including exact 0.0 on DAG/nilpotent matrices)
   and unshifted positive-vector Collatz-Wielandt brackets on irreducible |C| >= 2 SCCs after shifted
   primitive power iteration with positive-floor guard (eliminating v1.1 ZeroDivisionError on reducible V >= 0).
3. O(n^2) DAG exact finite-step orbit collapse certification (GLOBAL_FINITE_STEP_COLLAPSE_CERTIFIED):
   When the support graph of V >= 0 is acyclic (every Tarjan SCC of V has size 1 and V[i][i] == 0.0) with
   longest directed path depth L_dag <= n - 1, F^{L_dag + 1} is an exact constant map on R_{>0}^n for all
   real p > 0 (e.g., Theorem 2D.4 nilpotent shift), certified without big-integer Fraction blowup and
   without relaxing the unproved-gap guard on supercritical period-2 orbits under loose tol.
4. Layer 1b rescaled sharp spectral/row-sum threshold diagnostics for p > 1 (Theorem 1 of Zenodo 25653293):
   W_{ij} = V_{ij} * (b_j / sigma_j)^p / sigma_i vs kappa_c(p) = p^p / (p - 1)^{p + 1}, with optional
   use_sharp_threshold=True promotion to GLOBAL_SHARP_THRESHOLD_CERTIFIED while preserving 100% default
   backward compatibility with all 7 v1.1 self-tests.
"""

from fractions import Fraction
import json
import math
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple


def _is_finite_number(x: Any) -> bool:
    return isinstance(x, (int, float)) and not isinstance(x, bool) and math.isfinite(float(x))


def _apply_F(
    b: Sequence[float],
    sigma: Sequence[float],
    V: Sequence[Sequence[float]],
    p: float,
    x: Sequence[float],
) -> List[float]:
    n = len(b)
    xp = [xi ** p for xi in x]
    return [
        b[i] / (sigma[i] + sum(V[i][j] * xp[j] for j in range(n)))
        for i in range(n)
    ]


def _apply_F_exact(
    b_q: Sequence[Fraction],
    sigma_q: Sequence[Fraction],
    V_q: Sequence[Sequence[Fraction]],
    p_int: int,
    x_q: Sequence[Fraction],
) -> List[Fraction]:
    n = len(b_q)
    xp = [xi ** p_int for xi in x_q]
    return [
        b_q[i] / (sigma_q[i] + sum(V_q[i][j] * xp[j] for j in range(n)))
        for i in range(n)
    ]


def _thompson_dist(x: Sequence[float], y: Sequence[float]) -> float:
    return max(abs(math.log(xi / yi)) for xi, yi in zip(x, y))


def _q_box(
    sigma: Sequence[float],
    V: Sequence[Sequence[float]],
    p: float,
    W: Sequence[float],
) -> float:
    n = len(sigma)
    wp = [wi ** p for wi in W]
    out = 0.0
    for i in range(n):
        s = sum(V[i][j] * wp[j] for j in range(n))
        val = s / (sigma[i] + s)
        if val > out:
            out = val
    return out


def _tarjan_scc_nonnegative(A: Sequence[Sequence[float]]) -> List[List[int]]:
    """Iterative O(n^2) Tarjan strongly connected components on support graph {A[i][j] > 0}.

    Note: Tarjan emits SCCs in reverse topological order (sinks first).
    """
    n = len(A)
    index_counter = 0
    indices = [-1] * n
    lowlink = [0] * n
    on_stack = [False] * n
    stack: List[int] = []
    sccs: List[List[int]] = []

    for root in range(n):
        if indices[root] != -1:
            continue
        call_stack: List[Tuple[int, int]] = [(root, 0)]
        indices[root] = lowlink[root] = index_counter
        index_counter += 1
        stack.append(root)
        on_stack[root] = True

        while call_stack:
            u, next_v = call_stack[-1]
            advanced = False
            row_u = A[u]
            while next_v < n:
                w = next_v
                next_v += 1
                if row_u[w] <= 0.0:
                    continue
                if indices[w] == -1:
                    call_stack[-1] = (u, next_v)
                    indices[w] = lowlink[w] = index_counter
                    index_counter += 1
                    stack.append(w)
                    on_stack[w] = True
                    call_stack.append((w, 0))
                    advanced = True
                    break
                if on_stack[w] and indices[w] < lowlink[u]:
                    lowlink[u] = indices[w]
            if not advanced:
                call_stack.pop()
                if call_stack:
                    parent, _ = call_stack[-1]
                    if lowlink[u] < lowlink[parent]:
                        lowlink[parent] = lowlink[u]
                if lowlink[u] == indices[u]:
                    comp: List[int] = []
                    while True:
                        node = stack.pop()
                        on_stack[node] = False
                        comp.append(node)
                        if node == u:
                            break
                    sccs.append(comp)
    return sccs


def _dag_finite_collapse_steps(V: Sequence[Sequence[float]]) -> Optional[int]:
    """If support graph of V >= 0 is acyclic (DAG), return exact collapse step bound L_dag + 1 <= n; else None."""
    n = len(V)
    sccs = _tarjan_scc_nonnegative(V)
    if any(len(comp) != 1 or V[comp[0]][comp[0]] > 0.0 for comp in sccs):
        return None
    # sccs are in reverse topological order (sinks first): compute longest outgoing path depth in O(n^2).
    depth = [0] * n
    for comp in sccs:
        u = comp[0]
        row_u = V[u]
        best = 0
        for w in range(n):
            if row_u[w] > 0.0 and depth[w] + 1 > best:
                best = depth[w] + 1
        depth[u] = best
    return max(depth) + 1


def _irreducible_collatz_wielandt(
    A_sub: Sequence[Sequence[float]], iters: int = 120
) -> Tuple[float, float]:
    """Rigorous positive-vector Collatz-Wielandt bounds on an irreducible nonnegative m x m block (m >= 2)."""
    m = len(A_sub)
    max_row = max(sum(row) for row in A_sub)
    if max_row <= 0.0:
        return (0.0, 0.0)
    # Positive shift makes (A_sub + shift * I) primitive with the exact same Perron eigenvector as A_sub.
    shift = 0.5 * max_row
    w = [1.0 / m] * m
    min_safe = 1e-300
    for _ in range(iters):
        Aw_shifted = [
            sum(A_sub[i][j] * w[j] for j in range(m)) + shift * w[i]
            for i in range(m)
        ]
        s = sum(Aw_shifted)
        if s <= 0.0 or not math.isfinite(s):
            break
        w_next = [val / s for val in Aw_shifted]
        if any((not math.isfinite(wi)) or wi <= min_safe for wi in w_next):
            break
        w = w_next

    # Evaluate Collatz-Wielandt ratios directly on unshifted A_sub with strictly positive w > 0.
    ratios = [
        sum(A_sub[i][j] * w[j] for j in range(m)) / w[i]
        for i in range(m)
    ]
    return (max(0.0, min(ratios)), max(0.0, max(ratios)))


def _collatz_wielandt_bounds(
    A: Sequence[Sequence[float]], delta: float = 1e-6, iters: int = 120
) -> Tuple[float, float]:
    """Underflow-safe two-sided spectral radius bounds for arbitrary reducible or irreducible A >= 0.

    Note: `delta` is retained in signature for drop-in v1.1 caller compatibility.
    """
    _ = delta
    n = len(A)
    if n == 0:
        return (0.0, 0.0)
    sccs = _tarjan_scc_nonnegative(A)
    rho_lo = 0.0
    rho_hi = 0.0
    for comp in sccs:
        if len(comp) == 1:
            idx = comp[0]
            diag_val = max(0.0, float(A[idx][idx]))
            lo_c, hi_c = diag_val, diag_val
        else:
            sub = [[float(A[i][j]) for j in comp] for i in comp]
            lo_c, hi_c = _irreducible_collatz_wielandt(sub, iters=iters)
        if lo_c > rho_lo:
            rho_lo = lo_c
        if hi_c > rho_hi:
            rho_hi = hi_c
    return (rho_lo, rho_hi)


def _boxes_disjoint(
    a1: Sequence[float], c1: Sequence[float], a2: Sequence[float], c2: Sequence[float]
) -> bool:
    return any(c1[i] < a2[i] or c2[i] < a1[i] for i in range(len(a1)))


def _check_trap_box(
    b: Sequence[float],
    sigma: Sequence[float],
    V: Sequence[Sequence[float]],
    p: float,
    a: Sequence[float],
    c: Sequence[float],
    exact_int_p: Optional[int],
) -> Tuple[bool, str]:
    n = len(a)
    if any(ai <= 0.0 or ai >= ci for ai, ci in zip(a, c)):
        return (False, "invalid_box")
    # Guard exact Q two-step composition to moderate (n, p_int) to prevent exponential big-int DoS.
    if exact_int_p is not None and n <= 12 and exact_int_p <= 4:
        b_q = [Fraction(x) for x in b]
        s_q = [Fraction(x) for x in sigma]
        V_q = [[Fraction(x) for x in row] for row in V]
        a_q = [Fraction(x) for x in a]
        c_q = [Fraction(x) for x in c]
        f2a = _apply_F_exact(
            b_q, s_q, V_q, exact_int_p, _apply_F_exact(b_q, s_q, V_q, exact_int_p, a_q)
        )
        f2c = _apply_F_exact(
            b_q, s_q, V_q, exact_int_p, _apply_F_exact(b_q, s_q, V_q, exact_int_p, c_q)
        )
        ok = all(a_q[i] < f2a[i] and f2c[i] < c_q[i] for i in range(n))
        return (ok, "exact_rational")
    f2a = _apply_F(b, sigma, V, p, _apply_F(b, sigma, V, p, a))
    f2c = _apply_F(b, sigma, V, p, _apply_F(b, sigma, V, p, c))
    ok = all(
        f2a[i] - a[i] > 1e-12 * max(1.0, abs(a[i]))
        and c[i] - f2c[i] > 1e-12 * max(1.0, abs(c[i]))
        for i in range(n)
    )
    return (ok, "float_margin_1e-12")


def _certify_disjoint_trap_boxes(
    b: Sequence[float],
    sigma: Sequence[float],
    V: Sequence[Sequence[float]],
    p: float,
    u: Sequence[float],
    v: Sequence[float],
) -> Dict[str, Any]:
    exact_int_p = int(p) if (p >= 1.0 and float(p).is_integer()) else None
    for delta in (1e-2, 1e-3, 1e-4, 1e-5):
        a1 = [ui * (1.0 - delta) for ui in u]
        c1 = [ui * (1.0 + delta) for ui in u]
        a2 = [vi * (1.0 - delta) for vi in v]
        c2 = [vi * (1.0 + delta) for vi in v]
        if not _boxes_disjoint(a1, c1, a2, c2):
            continue
        ok1, mode1 = _check_trap_box(b, sigma, V, p, a1, c1, exact_int_p)
        if not ok1:
            continue
        ok2, _ = _check_trap_box(b, sigma, V, p, a2, c2, exact_int_p)
        if ok2:
            return {
                "certified": True,
                "arithmetic": mode1,
                "delta": delta,
                "box_minus": {"lower": a1, "upper": c1},
                "box_plus": {"lower": a2, "upper": c2},
            }
    return {
        "certified": False,
        "arithmetic": None,
        "delta": None,
        "box_minus": None,
        "box_plus": None,
    }


def _evaluate_sharp_threshold_layer(
    b: Sequence[float],
    sigma: Sequence[float],
    V: Sequence[Sequence[float]],
    p: float,
    exact_int_p: Optional[int],
) -> Dict[str, Any]:
    """Evaluate rescaled coupling matrix W_{ij} = V_{ij}*(b_j/sigma_j)^p / sigma_i vs kappa_c(p)."""
    if p <= 1.0:
        return {
            "applicable": False,
            "kappa_c": None,
            "max_row_sum_W": None,
            "rho_W_lower": None,
            "rho_W_upper": None,
            "row_sum_certified": False,
            "spectral_certified": False,
        }
    n = len(b)
    kappa_c = (p ** p) / ((p - 1.0) ** (p + 1.0))
    u_pow = [(b[j] / sigma[j]) ** p for j in range(n)]
    W = [
        [(V[i][j] * u_pow[j]) / sigma[i] for j in range(n)]
        for i in range(n)
    ]
    max_row_W = max(sum(row) for row in W)
    rho_w_lo, rho_w_hi = _collatz_wielandt_bounds(W)

    if exact_int_p is not None and 1 < exact_int_p <= 8 and n <= 32:
        b_q = [Fraction(x) for x in b]
        s_q = [Fraction(x) for x in sigma]
        V_q = [[Fraction(x) for x in row] for row in V]
        kappa_q = Fraction(exact_int_p ** exact_int_p, (exact_int_p - 1) ** (exact_int_p + 1))
        up_q = [(b_q[j] / s_q[j]) ** exact_int_p for j in range(n)]
        row_sums_q = [
            sum((V_q[i][j] * up_q[j]) / s_q[i] for j in range(n))
            for i in range(n)
        ]
        # Theorem 1 (Zenodo 25653293): max_i sum_j W_{ij} <= kappa_c(p) => rho(W) <= kappa_c(p).
        row_sum_cert = max(row_sums_q) <= kappa_q
    else:
        row_sum_cert = max_row_W < kappa_c * (1.0 - 1e-12)

    spectral_cert = row_sum_cert or (rho_w_hi < kappa_c * (1.0 - 1e-12))
    return {
        "applicable": True,
        "kappa_c": kappa_c,
        "max_row_sum_W": max_row_W,
        "rho_W_lower": rho_w_lo,
        "rho_W_upper": rho_w_hi,
        "row_sum_certified": row_sum_cert,
        "spectral_certified": spectral_cert,
    }


def certify_divnorm(
    b: Sequence[float],
    sigma: Sequence[float],
    V: Sequence[Sequence[float]],
    p: float,
    tol: float = 1e-10,
    max_sandwich_iters: int = 2000,
    use_sharp_threshold: bool = False,
) -> Dict[str, Any]:
    """Certify global convergence, disjoint F^2 trap-box non-globality, or unresolved status."""
    n = len(b)
    if n == 0 or len(sigma) != n or len(V) != n or any(len(row) != n for row in V):
        raise ValueError("Dimension mismatch among b, sigma, V")
    if (
        not _is_finite_number(p)
        or not _is_finite_number(tol)
        or not isinstance(max_sandwich_iters, int)
        or isinstance(max_sandwich_iters, bool)
    ):
        raise ValueError("Require finite numeric p, tol and integer max_sandwich_iters")
    if tol <= 0.0 or max_sandwich_iters < 0:
        raise ValueError("Require tol > 0 and max_sandwich_iters >= 0")
    if any((not _is_finite_number(bi)) or bi <= 0.0 for bi in b):
        raise ValueError("Require finite b > 0")
    if any((not _is_finite_number(si)) or si <= 0.0 for si in sigma):
        raise ValueError("Require finite sigma > 0")
    if p <= 0.0:
        raise ValueError("Require finite p > 0")
    if any((not _is_finite_number(V[i][j])) or V[i][j] < 0.0 for i in range(n) for j in range(n)):
        raise ValueError("Require finite V >= 0")

    exact_int_p = int(p) if (p >= 1.0 and float(p).is_integer()) else None

    U = [b[i] / sigma[i] for i in range(n)]
    L = _apply_F(b, sigma, V, p, U)
    FL = _apply_F(b, sigma, V, p, L)

    pq_U = p * _q_box(sigma, V, p, U)
    pq_FL = p * _q_box(sigma, V, p, FL)
    layer1_certified = pq_FL < 1.0

    d_L_FL = _thompson_dist(L, FL)
    steps_bound_tol = None
    if layer1_certified:
        if d_L_FL <= tol or pq_FL == 0.0:
            steps_bound_tol = 3
        else:
            steps_bound_tol = 3 + max(0, math.ceil(math.log(tol / d_L_FL) / math.log(pq_FL)))

    layer1b = _evaluate_sharp_threshold_layer(b, sigma, V, p, exact_int_p)
    dag_collapse_steps = _dag_finite_collapse_steps(V)

    u = list(L)
    v = list(U)
    sandwich_iters = 0
    sandwich_gap = _thompson_dist(u, v)
    for k in range(1, max_sandwich_iters + 1):
        if sandwich_gap <= tol:
            break
        u = _apply_F(b, sigma, V, p, _apply_F(b, sigma, V, p, u))
        v = _apply_F(b, sigma, V, p, _apply_F(b, sigma, V, p, v))
        sandwich_iters = k
        sandwich_gap = _thompson_dist(u, v)
        if sandwich_gap <= tol:
            break

    pq_absorbing_box = p * _q_box(sigma, V, p, v)
    absorbing_box_certified = pq_absorbing_box < 1.0
    # Starting from U_i = b_i / sigma_i (already exact at sinks), v_k = F^{2k}(U) and u_k = F^{2k+1}(U)
    # reach exact x* once 2 * k >= dag_collapse_steps - 1, while F^{dag_collapse_steps} is constant on R_{>0}^n.
    exact_finite_collapse = (
        dag_collapse_steps is not None and 2 * sandwich_iters >= (dag_collapse_steps - 1)
    )

    trap_cert: Dict[str, Any] = {
        "certified": False,
        "arithmetic": None,
        "delta": None,
        "box_minus": None,
        "box_plus": None,
    }
    if layer1_certified:
        global_status = "GLOBAL_CONTRACTIVE_CERTIFIED"
    elif absorbing_box_certified:
        global_status = "GLOBAL_ABSORBING_BOX_CERTIFIED"
    elif exact_finite_collapse:
        global_status = "GLOBAL_FINITE_STEP_COLLAPSE_CERTIFIED"
    elif use_sharp_threshold and layer1b["spectral_certified"]:
        global_status = "GLOBAL_SHARP_THRESHOLD_CERTIFIED"
    elif sandwich_gap <= tol:
        global_status = "SANDWICH_GAP_WITHIN_TOL_UNPROVED"
    else:
        trap_cert = _certify_disjoint_trap_boxes(b, sigma, V, p, u, v)
        if trap_cert["certified"]:
            global_status = "NONGLOBAL_TRAPBOX_CERTIFIED"
        else:
            global_status = "UNRESOLVED_SANDWICH_OPEN"

    x_ref = [math.sqrt(ui * vi) for ui, vi in zip(u, v)]
    fx_ref = _apply_F(b, sigma, V, p, x_ref)
    fp_residual = _thompson_dist(x_ref, fx_ref)
    if fp_residual <= tol:
        x_ref_p = [xi ** p for xi in x_ref]
        A_ref = [
            [
                (V[i][j] * x_ref_p[j]) / (sigma[i] + sum(V[i][m] * x_ref_p[m] for m in range(n)))
                for j in range(n)
            ]
            for i in range(n)
        ]
        rho_lo, rho_hi = _collatz_wielandt_bounds(A_ref)
        layer3_block: Dict[str, Any] = {
            "scope": "LOCAL_ASYMPTOTIC_ONLY",
            "status": "EVALUATED_AT_FIXED_POINT",
            "eval_point": x_ref,
            "fixed_point_residual": fp_residual,
            "p_rho_lower": p * rho_lo,
            "p_rho_upper": p * rho_hi,
        }
    else:
        layer3_block = {
            "scope": "LOCAL_ASYMPTOTIC_ONLY",
            "status": "NOT_EVALUATED_FIXED_POINT_UNKNOWN",
            "eval_point": x_ref,
            "fixed_point_residual": fp_residual,
            "p_rho_lower": None,
            "p_rho_upper": None,
        }

    return {
        "global_status": global_status,
        "layer1": {
            "p_q_U": pq_U,
            "p_q_FL": pq_FL,
            "certified": layer1_certified,
            "steps_bound_tol": steps_bound_tol,
        },
        "layer1b_sharp_threshold": layer1b,
        "layer2_sandwich": {
            "iterations": sandwich_iters,
            "thompson_gap": sandwich_gap,
            "p_q_absorbing_box": pq_absorbing_box,
            "absorbing_box_certified": absorbing_box_certified,
            "exact_finite_collapse_certified": exact_finite_collapse,
            "dag_collapse_steps": dag_collapse_steps,
            "x_minus": u,
            "x_plus": v,
            "trap_box_cert": trap_cert,
        },
        "layer3_local_only": layer3_block,
    }


def _self_test() -> None:
    # 1. 0 < p <= 1 guaranteed global contraction
    r1 = certify_divnorm([2.0, 3.0], [1.0, 1.0], [[0.5, 1.0], [1.0, 0.5]], p=0.75)
    assert r1["global_status"] == "GLOBAL_CONTRACTIVE_CERTIFIED"
    assert r1["layer2_sandwich"]["thompson_gap"] <= 1e-10
    assert r1["layer3_local_only"]["status"] == "EVALUATED_AT_FIXED_POINT"

    # 2. p > 1 primitive witness: Layer 1 fails (p*q_FL > 1), absorbing box certifies global contraction
    r2 = certify_divnorm([7.0, 7.0, 7.0], [4.0, 4.0, 4.0], [[1.0] * 3 for _ in range(3)], p=2.0)
    assert r2["layer1"]["certified"] is False
    assert r2["global_status"] == "GLOBAL_ABSORBING_BOX_CERTIFIED"
    assert r2["layer2_sandwich"]["p_q_absorbing_box"] < 1.0
    assert r2["layer3_local_only"]["status"] == "EVALUATED_AT_FIXED_POINT"
    assert abs(r2["layer3_local_only"]["p_rho_upper"] - 6.0 / 7.0) < 1e-9
    assert (r2["layer3_local_only"]["p_rho_upper"] - r2["layer3_local_only"]["p_rho_lower"]) < 1e-14

    # 3. p = 2, V > 0 unique fixed point counterexample: certified disjoint F^2 trap boxes + Layer 3 gated
    r3 = certify_divnorm([23.0 / 8.0, 319.0 / 25.0], [1.0, 1.0], [[1.0 / 50.0, 2.0 / 5.0], [8.0, 16.0 / 25.0]], p=2.0)
    assert r3["global_status"] == "NONGLOBAL_TRAPBOX_CERTIFIED"
    assert r3["layer2_sandwich"]["trap_box_cert"]["arithmetic"] == "exact_rational"
    assert r3["layer3_local_only"]["status"] == "NOT_EVALUATED_FIXED_POINT_UNKNOWN"
    assert r3["layer3_local_only"]["p_rho_upper"] is None

    # 4. p = 2, n = 2 toggle switch: certified disjoint F^2 trap boxes + Layer 3 sign-inversion prevented
    r4 = certify_divnorm([6.0, 6.0], [2.0, 2.0], [[0.0, 1.0], [1.0, 0.0]], p=2.0)
    assert r4["global_status"] == "NONGLOBAL_TRAPBOX_CERTIFIED"
    assert r4["layer2_sandwich"]["trap_box_cert"]["arithmetic"] == "exact_rational"
    assert r4["layer3_local_only"]["status"] == "NOT_EVALUATED_FIXED_POINT_UNKNOWN"
    assert r4["layer3_local_only"]["fixed_point_residual"] > 1e-2
    assert r4["layer3_local_only"]["p_rho_lower"] is None

    # 5a. Regression: critical 1D threshold b=2, sigma=1, v=1, p=2 (default 3-layer vs sharp threshold)
    r5a = certify_divnorm([2.0], [1.0], [[1.0]], p=2.0, tol=1e-10, max_sandwich_iters=2000)
    assert r5a["global_status"] == "UNRESOLVED_SANDWICH_OPEN"
    assert r5a["layer2_sandwich"]["thompson_gap"] > 1e-3
    assert r5a["layer1b_sharp_threshold"]["spectral_certified"] is True
    r5a_sharp = certify_divnorm(
        [2.0], [1.0], [[1.0]], p=2.0, tol=1e-10, max_sandwich_iters=2000, use_sharp_threshold=True
    )
    assert r5a_sharp["global_status"] == "GLOBAL_SHARP_THRESHOLD_CERTIFIED"

    # 5b. Regression: sub-threshold slow global convergence with capped iteration budget
    r5b = certify_divnorm([1.9999], [1.0], [[1.0]], p=2.0, tol=1e-10, max_sandwich_iters=200)
    assert r5b["global_status"] == "UNRESOLVED_SANDWICH_OPEN"
    assert r5b["layer1b_sharp_threshold"]["spectral_certified"] is True

    # 6. Regression: supercritical 1D period-2 with loose tol=0.05 must NOT falsely certify global convergence
    r6 = certify_divnorm([2.0 + 1e-6], [1.0], [[1.0]], p=2.0, tol=0.05, max_sandwich_iters=2000)
    assert r6["global_status"] == "SANDWICH_GAP_WITHIN_TOL_UNPROVED"
    assert r6["layer2_sandwich"]["thompson_gap"] <= 0.05
    assert r6["layer2_sandwich"]["p_q_absorbing_box"] > 1.0
    assert r6["layer2_sandwich"]["exact_finite_collapse_certified"] is False

    # 8. Reducible V >= 0 regression (crashed v1.1 with ZeroDivisionError at power-iteration step 57)
    r8 = certify_divnorm([2.0, 1.0], [1.0, 1.0], [[1.0, 0.0], [0.0, 0.0]], p=1.0)
    assert r8["global_status"] == "GLOBAL_CONTRACTIVE_CERTIFIED"
    assert r8["layer3_local_only"]["status"] == "EVALUATED_AT_FIXED_POINT"
    assert abs(r8["layer3_local_only"]["p_rho_lower"] - 0.5) < 1e-9
    assert r8["layer3_local_only"]["p_rho_lower"] == r8["layer3_local_only"]["p_rho_upper"]

    # 9. Reducible small-eigenvalue accuracy regression (v1.1 lower bound stuck at 0.0 on diag(0.01, 0.0))
    lo9, hi9 = _collatz_wielandt_bounds([[0.01, 0.0], [0.0, 0.0]])
    assert lo9 == 0.01 and hi9 == 0.01

    # 10. Periodic irreducible 2x2 toggle spectral radius accuracy (rho([[0, 2], [0.5, 0]]) == 1.0)
    lo10, hi10 = _collatz_wielandt_bounds([[0.0, 2.0], [0.5, 0.0]])
    assert abs(lo10 - 1.0) < 1e-12 and abs(hi10 - 1.0) < 1e-12

    # 11. Theorem 2D.4 nilpotent 3x3 shift: exact 3-step DAG collapse (u_2 == v_2) and exact p*rho(A*) == 0.0
    r11 = certify_divnorm(
        [2.0, 2.0, 2.0],
        [1.0, 1.0, 1.0],
        [[0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [0.0, 0.0, 0.0]],
        p=2.0,
    )
    assert r11["global_status"] == "GLOBAL_FINITE_STEP_COLLAPSE_CERTIFIED"
    assert r11["layer2_sandwich"]["exact_finite_collapse_certified"] is True
    assert r11["layer2_sandwich"]["dag_collapse_steps"] == 3
    assert r11["layer2_sandwich"]["p_q_absorbing_box"] == 1.6
    assert r11["layer3_local_only"]["p_rho_lower"] == 0.0
    assert r11["layer3_local_only"]["p_rho_upper"] == 0.0

    # 12. High-dimensional non-integer p=2.5 25-node DAG shift (zero Fraction blowup, exact 25-step collapse)
    n_dag = 25
    V_dag = [[2.0 if j == i + 1 else 0.0 for j in range(n_dag)] for i in range(n_dag)]
    r12 = certify_divnorm([3.0] * n_dag, [1.0] * n_dag, V_dag, p=2.5)
    assert r12["global_status"] == "GLOBAL_FINITE_STEP_COLLAPSE_CERTIFIED"
    assert r12["layer2_sandwich"]["dag_collapse_steps"] == 25
    assert r12["layer3_local_only"]["p_rho_upper"] == 0.0

    # 13. V == 0 trivial feedforward system (pq_FL == 0.0 logarithm guard)
    r13 = certify_divnorm([3.0, 5.0], [1.0, 2.0], [[0.0, 0.0], [0.0, 0.0]], p=2.0)
    assert r13["global_status"] == "GLOBAL_CONTRACTIVE_CERTIFIED"
    assert r13["layer1"]["steps_bound_tol"] == 3
    assert r13["layer3_local_only"]["p_rho_upper"] == 0.0

    # 14. Strict input validation against NaN, Inf, bool, non-positive tol, negative max_sandwich_iters
    for bad_kwargs in (
        {"b": [float("nan")], "sigma": [1.0], "V": [[1.0]], "p": 1.0},
        {"b": [1.0], "sigma": [float("inf")], "V": [[1.0]], "p": 1.0},
        {"b": [1.0], "sigma": [1.0], "V": [[float("nan")]], "p": 1.0},
        {"b": [1.0], "sigma": [1.0], "V": [[1.0]], "p": float("nan")},
        {"b": [True], "sigma": [1.0], "V": [[1.0]], "p": 1.0},
        {"b": [1.0], "sigma": [1.0], "V": [[1.0]], "p": 1.0, "tol": 0.0},
        {"b": [1.0], "sigma": [1.0], "V": [[1.0]], "p": 1.0, "tol": float("nan")},
        {"b": [1.0], "sigma": [1.0], "V": [[1.0]], "p": 1.0, "max_sandwich_iters": -1},
    ):
        raised = False
        try:
            certify_divnorm(**bad_kwargs)
        except ValueError:
            raised = True
        assert raised, f"Expected ValueError for {bad_kwargs}"

    print("ALL_14_TESTS_PASS")


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        _self_test()
    else:
        payload = json.load(sys.stdin)
        print(json.dumps(certify_divnorm(**payload), indent=2))
