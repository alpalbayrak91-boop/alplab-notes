#!/usr/bin/env python3
"""Alp Albayrak (2026-12-31, Rev. 4 R3 / v1.0.2): Oz-izleme geri-tepmeli Kalman-Bucy / LQG
ve uyku baslangici ilk-gecis (FPT) tam yeniden-uretim ve dogrulama betigi.

Kapsam (20/20 deterministik dogrulama kapisi, --mode full ve --mode stdlib):
(1) Teorem 1 (Rejim I sonlu optimum m*=5.1995; Rejim IIb/III m=10 varyans artisi)
    ve Teorem 2 (m_max=15 uykusuzluk tuzagi: k in {10, 3} x {aware, naive_lam0}),
(2) m -> sonsuz Var_n0/Var_aw kubbesi (m_peak=33.2529, 1.4449x -> 1) ve 2B somatik
    vekil kesin Kalman ortogonallik ozdesligi (Var_x^2B = 0.4068 < V_0 = 0.5000),
(3) Etkin 1B OU izdusumu kesin 1F1 Dirichlet bas ozdegeri, 1. mertebe difuzyon-kutusu
    hatasi (r<=sqrt(2) icin <%0.08; r<=1.5 icin <%0.13) ve Kramers kucumseme oranlari
    (aware 1.92x-41.79x; naive_lam0 1.92x-64.25x),
(4) m=0 kesin 1B OU MFPT integrali (1.147237) ve Broadie-Glasserman-Kou sureklilik
    sabiti (-zeta(1/2)/sqrt(2*pi) = 0.582597),
(5) Gecikmeli 2B somatik vekil kuyruk-duzeltmeli Parseval frekans integrali
    (alpha*tau_z,c = 0.8154; 1B eslenmis kazanc 0.7248 -> +%12.5 net 2B filtre katkisi),
(6) Bes politika es-tohumlu (CRN) Monte Carlo tablolari, suruklenme (mu_a,c) ve
    band-tutma (T_hold,c) tersinme esikleri ile 2B vekilin ustunlugunu sinirlayan
    3 karsi-rejim (kisa T_hold=0.05, Rejim I zayif vekil ve tau_z in {1.20, 2.00}).

Stdlib-uyumlu (numpy varsa hizli tam mod, yoksa saf Python); 0 ciplak assert.
"""
import argparse
import cmath
import math
import random

try:
    import numpy as np
    HAS_NP = True
except ImportError:
    np = None
    HAS_NP = False


def riccati_K(m, a=1.0, sw=1.0, sv=1.0, lam=0.5625):
    if m <= 0.0:
        return 0.0
    return math.sqrt(a * a + m * (sw * sw + lam * m) / (sv * sv)) - a


def policy_params(policy, m, mu_a=0.0, a=1.0, sw=1.0, sv=1.0, lam=0.5625):
    """Returns (K_gain, drift_xh) for policy in {'wuwei','aware','naive_drift','naive_lam0'}."""
    if policy == "wuwei" or m <= 0.0:
        return 0.0, 0.0
    if policy == "aware":
        return riccati_K(m, a, sw, sv, lam), mu_a * m
    if policy == "naive_drift":
        return riccati_K(m, a, sw, sv, lam), 0.0
    if policy == "naive_lam0":
        return riccati_K(m, a, sw, sv, 0.0), 0.0
    raise ValueError(f"Bilinmeyen politika: {policy}")


def exact_steady_mean(m, mu_a, policy="aware", a=1.0, b=1.0, k=3.0, sw=1.0, sv=1.0, lam=0.5625):
    if m <= 0.0 or mu_a == 0.0 or policy == "wuwei":
        return 0.0
    if policy == "aware":
        return (mu_a * m) / (a + b * k)
    K, _ = policy_params(policy, m, mu_a, a, sw, sv, lam)
    return (mu_a * m * (a + b * k + K)) / (a * (a + b * k + K) + b * k * K)


def exact_lyapunov_2x2(m, policy="aware", a=1.0, b=1.0, k=3.0, sw=1.0, sv=1.0, lam=0.5625):
    """Exact continuous-time Lyapunov solver for [x, xhat] covariance (pure math).
    A = [[-a, -b*k], [K, -(a + b*k + K)]], Q = [[sw^2 + lam*m, 0], [0, K^2 * sv^2 / m]].
    Returns (Var_x, Cov_xxh, Var_xh, Var_err).
    """
    if m <= 0.0 or policy == "wuwei":
        vx = (sw * sw) / (2.0 * a)
        return vx, 0.0, 0.0, vx
    K, _ = policy_params(policy, m, 0.0, a, sw, sv, lam)
    q11 = sw * sw + lam * m
    q22 = (K * K * sv * sv) / m
    a11, a12 = -a, -b * k
    a21, a22 = K, -(a + b * k + K)
    c12 = (a11 + a22) - (a21 * a12) / a11 - (a12 * a21) / a22
    rhs = (a21 * q11) / (2.0 * a11) + (a12 * q22) / (2.0 * a22)
    s12 = rhs / c12
    s11 = (-q11 - 2.0 * a12 * s12) / (2.0 * a11)
    s22 = (-q22 - 2.0 * a21 * s12) / (2.0 * a22)
    verr = s11 - 2.0 * s12 + s22
    return s11, s12, s22, verr


def hyp1f1_half(q, z, tol=1e-15, max_terms=2000):
    """Evaluates confluent hypergeometric 1F1(-q; 1/2; z) via convergent power series."""
    a_param = -q
    term = 1.0
    total = 1.0
    for idx in range(max_terms):
        term *= (a_param + idx) * z / ((0.5 + idx) * (idx + 1))
        total += term
        if idx > 5 and abs(term) <= tol * max(1.0, abs(total)):
            break
    return total


def exact_ou_dirichlet_q(r, tol=1e-13):
    """Smallest positive root q = lambda_1 / (2*alpha_eff) of 1F1(-q; 1/2; r^2/2) = 0."""
    z = 0.5 * r * r
    q_est = (math.pi * math.pi) / (8.0 * r * r) - 0.25 + 0.125 * r * r * (1.0 / 3.0 - 2.0 / (math.pi * math.pi))
    lo = max(1e-8, 0.5 * q_est)
    while hyp1f1_half(lo, z) <= 0.0:
        lo *= 0.5
    hi = max(lo * 2.0, 1.5 * q_est + 0.5)
    while hyp1f1_half(hi, z) >= 0.0:
        hi *= 1.5
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if hyp1f1_half(mid, z) > 0.0:
            lo = mid
        else:
            hi = mid
        if hi - lo <= tol * max(1.0, mid):
            break
    return 0.5 * (lo + hi)


def dirichlet_and_kramers_rates(m, eps, policy="aware", a=1.0, b=1.0, k=3.0, sw=1.0, sv=1.0, lam=0.5625):
    """Computes effective 1D Markov OU projection ratio r=eps/s_eq, exact 1F1 Dirichlet
    principal eigenvalue lam_1, 1st-order perturbed diffusion-box approximation lam_box_1st,
    and classical 2-sided 1D OU Kramers asymptotic rate lam_kr_asym.
    """
    vx, _, _, _ = exact_lyapunov_2x2(m, policy, a, b, k, sw, sv, lam)
    sx2 = sw * sw + lam * m
    s_eq = math.sqrt(vx)
    alpha_eff = sx2 / (2.0 * vx)
    r = eps / s_eq
    lam_1 = 2.0 * alpha_eff * exact_ou_dirichlet_q(r)
    lam_box_1st = (
        (math.pi * math.pi * sx2) / (8.0 * eps * eps)
        + (alpha_eff * alpha_eff * eps * eps * (1.0 / 3.0 - 2.0 / (math.pi * math.pi))) / (2.0 * sx2)
        - 0.5 * alpha_eff
    )
    lam_kr_asym = math.sqrt(2.0 / math.pi) * alpha_eff * r * math.exp(-0.5 * r * r)
    return r, alpha_eff, lam_1, lam_box_1st, lam_kr_asym


def exact_ou_mfpt_to_zero(x0=1.0, a=1.0, sw=1.0, steps=400):
    """Exact 1D Ornstein-Uhlenbeck MFPT from x0 > 0 to absorbing boundary 0 (m=0 Wu Wei):
    T(x0) = (sqrt(pi)/a) * int_0^{x0*sqrt(a)/sw} exp(u^2) * erfc(u) du.
    """
    z = x0 * math.sqrt(a) / sw
    h = z / steps
    acc = 0.0
    for idx in range(steps + 1):
        u = idx * h
        w = 1.0 if (idx == 0 or idx == steps) else (4.0 if idx % 2 == 1 else 2.0)
        acc += w * math.exp(u * u) * math.erfc(u)
    return (math.sqrt(math.pi) / a) * (h / 3.0) * acc


def bgk_constant_stdlib(n_sum=50, m_bern=10):
    """Exact Broadie-Glasserman-Kou discrete barrier continuity constant -zeta(1/2)/sqrt(2*pi)
    via pure-stdlib Euler-Maclaurin summation of Riemann zeta(1/2).
    """
    s = 0.5
    total = sum(idx ** (-s) for idx in range(1, n_sum)) + (n_sum ** (1.0 - s)) / (s - 1.0) + 0.5 * (n_sum ** (-s))
    bern = [0.0] * (2 * m_bern + 1)
    bern[0] = 1.0
    for m_idx in range(1, 2 * m_bern + 1):
        bern[m_idx] = -sum(math.comb(m_idx + 1, j) * bern[j] for j in range(m_idx)) / (m_idx + 1)
    poch = s
    for k_idx in range(1, m_bern + 1):
        if k_idx > 1:
            poch *= (s + 2 * k_idx - 3) * (s + 2 * k_idx - 2)
        total += (bern[2 * k_idx] / math.factorial(2 * k_idx)) * poch * (n_sum ** (-s - 2 * k_idx + 1))
    return -total / math.sqrt(2.0 * math.pi)


def solve_2d_riccati(a=1.0, beta=1.0, c=1.5, sw=1.0, sz=0.3, sv=1.0, mz=10.0, dt=0.002, steps=15000):
    ri = mz / (sv * sv)
    p00, p01, p11 = 0.5, 0.0, 0.5
    for _ in range(steps):
        p00 += (-2.0 * a * p00 + sw * sw - ri * p01 * p01) * dt
        p01 += (-(a + beta) * p01 + c * p00 - ri * p01 * p11) * dt
        p11 += (-2.0 * beta * p11 + 2.0 * c * p01 + sz * sz - ri * p11 * p11) * dt
    return p00, p01, p11, p01 * ri, p11 * ri


def parseval_1d_delay_var(tau, m, lam=0.0, a=1.0, b=1.0, k=3.0, sw=1.0, sv=1.0, w_max=500.0, n_pts=4001, with_tail=True):
    """Exact stationary Var(x) under delayed 1D observation dy(t)=x(t-tau)dt + (sv/sqrt(m))dV
    with asymptotic high-frequency tail sx^2 / (pi * w_max).
    """
    K = riccati_K(m, a, sw, sv, lam)
    sx2 = sw * sw + lam * m
    sv2 = (K * K * sv * sv) / m
    dw = w_max / (n_pts - 1)
    if HAS_NP:
        ws = np.linspace(0.0, w_max, n_pts)
        ed = np.exp(-1j * ws * tau)
        det = (1j * ws + a) * (1j * ws + a + b * k + K) + b * k * K * ed
        psd = (np.abs((1j * ws + a + b * k + K) / det) ** 2) * sx2 + (np.abs((-b * k) / det) ** 2) * sv2
        integ = float((np.sum(psd) - 0.5 * (psd[0] + psd[-1])) * dw)
    else:
        acc = 0.0
        for idx in range(n_pts):
            w = idx * dw
            iw = 1j * w
            ed = cmath.exp(-iw * tau)
            det = (iw + a) * (iw + a + b * k + K) + b * k * K * ed
            val = (abs((iw + a + b * k + K) / det) ** 2) * sx2 + (abs((-b * k) / det) ** 2) * sv2
            acc += (0.5 * val) if (idx == 0 or idx == n_pts - 1) else val
        integ = acc * dw
    tail = (sx2 / (math.pi * w_max)) if with_tail else 0.0
    return integ / math.pi + tail


def parseval_2d_proxy_delay_var(
    tau_z, k0, k1, a=1.0, beta=1.0, b=1.0, c=1.5, sw=1.0, sz=0.3, sv=1.0, mz=10.0, ki=3.0,
    w_max=500.0, n_pts=4001, with_tail=True,
):
    """Exact stationary Var(x) for delayed 2D somatic proxy dy(t)=z(t-tau_z)dt + (sv/sqrt(mz))dV
    via closed-form block Schur determinant (stdlib + numpy compatible) and high-frequency tail.
    """
    bk = b * ki
    sy = sv / math.sqrt(mz)
    dw = w_max / (n_pts - 1)
    if HAS_NP:
        ws = np.linspace(0.0, w_max, n_pts)
        iw = 1j * ws
        ed = np.exp(-iw * tau_z)
        p1 = iw + a
        p2 = iw + beta
        q1 = iw + a + bk
        q2 = iw + beta + k1
        dq = q1 * q2 + c * k0
        k_eff = k0 * (q2 - k1) / dq
        g_z = k_eff * ed
        g_v = k_eff * sy
        denom = p1 + bk * g_z * (c / p2)
        hx_wx = sw / denom
        hx_wz = (-bk * g_z * (sz / p2)) / denom
        hx_v = (-bk * g_v) / denom
        psd = (np.abs(hx_wx) ** 2) + (np.abs(hx_wz) ** 2) + (np.abs(hx_v) ** 2)
        integ = float((np.sum(psd) - 0.5 * (psd[0] + psd[-1])) * dw)
    else:
        acc = 0.0
        for idx in range(n_pts):
            w = idx * dw
            iw = 1j * w
            ed = cmath.exp(-iw * tau_z)
            p1 = iw + a
            p2 = iw + beta
            q1 = iw + a + bk
            q2 = iw + beta + k1
            dq = q1 * q2 + c * k0
            k_eff = k0 * (q2 - k1) / dq
            g_z = k_eff * ed
            g_v = k_eff * sy
            denom = p1 + bk * g_z * (c / p2)
            hx_wx = sw / denom
            hx_wz = (-bk * g_z * (sz / p2)) / denom
            hx_v = (-bk * g_v) / denom
            val = (abs(hx_wx) ** 2) + (abs(hx_wz) ** 2) + (abs(hx_v) ** 2)
            acc += (0.5 * val) if (idx == 0 or idx == n_pts - 1) else val
        integ = acc * dw
    tail = ((sw * sw) / (math.pi * w_max)) if with_tail else 0.0
    return integ / math.pi + tail


def exact_1d_delay_var_2x2(tau, m, el=0.50, gamma=0.75):
    """Exact integral-free 2x2 Delay-Lyapunov stationary variance Var(x_inf; m, tau)
    in the delay-stable region (pure math, zero external dependencies).
    """
    lam_v = (el * el) / 4.0
    B = gamma / (1.0 - gamma)
    K = math.sqrt(1.0 + m * (1.0 + lam_v * m)) - 1.0
    A = 1.0 + B + K
    sx2 = 1.0 + lam_v * m
    sv2 = (K * K) / m
    disc = math.sqrt((A * A - 1.0) ** 2 + 4.0 * B * B * K * K)
    l1 = 0.5 * (1.0 + A * A + disc)
    l2 = 0.5 * (1.0 + A * A - disc)
    h = 0.5 * tau

    def t_ratio(lv):
        if lv > 1e-14:
            s = math.sqrt(lv)
            return math.tanh(s * h) / s
        if lv < -1e-14:
            w = math.sqrt(-lv)
            return math.tan(w * h) / w
        return h

    m11_0, m21_0, u1_0 = 0.0, 0.0, 0.0
    m12_0, m22_0, u2_0 = 0.0, 0.0, 0.0
    for idx, (lv, tv) in enumerate(((l1, t_ratio(l1)), (l2, t_ratio(l2)))):
        pe = B * (1.0 + A)
        qe = lv - 1.0 + B * K
        po = (-pe - B * qe) * tv
        qo = (K * pe - A * qe) * tv
        u11_0, u12_0 = pe - po, qe - qo
        u11_t, u12_t = pe + po, qe + qo
        r1 = u11_0 + B * u12_0
        r2 = (1.0 + A) * u12_0 + (B * K / A) * u12_t - K * u11_t
        if idx == 0:
            m11_0, m21_0, u1_0 = r1, r2, u11_0
        else:
            m12_0, m22_0, u2_0 = r1, r2, u11_0
    det_m = m11_0 * m22_0 - m12_0 * m21_0
    rhs1 = 0.5 * sx2
    rhs2 = -0.5 * B * sv2 / A
    c0 = (rhs1 * m22_0 - m12_0 * rhs2) / det_m
    c1 = (m11_0 * rhs2 - rhs1 * m21_0) / det_m
    return c0 * u1_0 + c1 * u2_0


def delayed_1d_zero_limit_threshold(el=0.50, gamma=0.75):
    """Exact universal m -> 0+ limit lim_{m->0+} alpha * tau_c(m) = ln(2*gamma / ((2-gamma)*El^2 + gamma^2))."""
    return math.log((2.0 * gamma) / ((2.0 - gamma) * el * el + gamma * gamma))


def bisect_scalar(fn, lo, hi, tol=1e-6, max_iter=60):
    flo = fn(lo)
    for _ in range(max_iter):
        mid = 0.5 * (lo + hi)
        if (hi - lo) <= tol:
            return mid
        fmid = fn(mid)
        if fmid == 0.0:
            return mid
        if (flo <= 0.0 <= fmid) or (fmid <= 0.0 <= flo):
            hi = mid
        else:
            lo, flo = mid, fmid
    return 0.5 * (lo + hi)


def sim_1d_crn_batch(
    configs,
    T_hold=0.0,
    eps=0.75,
    a=1.0,
    b=1.0,
    k=3.0,
    sw=1.0,
    sv=1.0,
    lam=0.5625,
    x0=1.0,
    T_max=30.0,
    dt=0.005,
    n=4000,
    seed=42,
    use_np=True,
):
    """Runs multiple (label, policy, m, mu_a) 1D policies on IDENTICAL path-wise noise draws (CRN).
    Returns dict[label] = (mean_T, surv_rate).
    """
    steps = int(round(T_max / dt))
    hold_steps = int(round(T_hold / dt))
    sdt = math.sqrt(dt)
    out = {}

    if use_np and HAS_NP:
        rng = np.random.default_rng(seed)
        sts = []
        for label, policy, m, mu_a in configs:
            K, dxh = policy_params(policy, m, mu_a, a, sw, sv, lam)
            sx = math.sqrt(sw * sw + lam * m) * sdt
            sy = (sv / math.sqrt(m)) * sdt if (m > 0.0 and policy != "wuwei") else 0.0
            sts.append([
                label,
                (m > 0.0 and policy != "wuwei"),
                K,
                mu_a * m,
                dxh,
                sx,
                sy,
                np.arange(n, dtype=np.int32),
                np.full(n, x0, dtype=np.float64),
                np.zeros(n, dtype=np.float64),
                np.zeros(n, dtype=np.int32),
                0.0,  # sum of hit times for finished paths
                0,    # count of finished paths
            ])
        active_sts = list(sts)
        chunk_sz = 200
        z_blk = None
        dt_a = 1.0 - a * dt
        for s in range(1, steps + 1):
            if not active_sts:
                break
            off = (s - 1) % chunk_sz
            if off == 0:
                z_blk = rng.standard_normal((min(chunk_sz, steps - s + 1), 2, n))
            zw_full = z_blk[off, 0]
            zv_full = z_blk[off, 1]
            t_now = s * dt
            still = []
            for st in active_sts:
                idx_a = st[7]
                xa = st[8]
                xha = st[9]
                zw = zw_full[idx_a]
                if st[1]:
                    zv = zv_full[idx_a]
                    u = (-k) * xha
                    nx = xa * dt_a + (b * u + st[3]) * dt + st[5] * zw
                    dy_err = (xa - xha) * dt + st[6] * zv
                    nxh = xha * dt_a + (b * u + st[4]) * dt + st[2] * dy_err
                    st[9] = nxh
                else:
                    nx = xa * dt_a + st[3] * dt + st[5] * zw
                st[8] = nx
                if hold_steps == 0:
                    reached = nx <= 0.0
                else:
                    sk = st[10]
                    sk += 1
                    sk *= (np.abs(nx) < eps)
                    if s < hold_steps:
                        still.append(st)
                        continue
                    reached = sk >= hold_steps
                if reached.any():
                    n_hit = int(reached.sum())
                    st[11] += n_hit * t_now
                    st[12] += n_hit
                    if st[12] == n:
                        continue
                    keep = ~reached
                    st[7] = idx_a[keep]
                    st[8] = st[8][keep]
                    if st[1]:
                        st[9] = st[9][keep]
                    if hold_steps > 0:
                        st[10] = st[10][keep]
                still.append(st)
            active_sts = still
        for st in sts:
            n_surv = n - st[12]
            out[st[0]] = ((st[11] + n_surv * T_max) / n, n_surv / n)
        return out

    rng = random.Random(seed)
    g = rng.gauss
    pre = []
    for label, policy, m, mu_a in configs:
        K, dxh = policy_params(policy, m, mu_a, a, sw, sv, lam)
        sx = math.sqrt(sw * sw + lam * m) * sdt
        sy = (sv / math.sqrt(m)) * sdt if (m > 0.0 and policy != "wuwei") else 0.0
        pre.append((label, policy, m, K, mu_a * m, dxh, sx, sy))
    totals = {c[0]: 0.0 for c in configs}
    survs = {c[0]: 0 for c in configs}
    for _ in range(n):
        xs = [x0] * len(pre)
        xhs = [0.0] * len(pre)
        sks = [0] * len(pre)
        dones = [False] * len(pre)
        hits = [T_max] * len(pre)
        rem = len(pre)
        for s in range(1, steps + 1):
            if rem == 0:
                break
            zw = g(0.0, 1.0)
            zv = g(0.0, 1.0)
            for j, (label, policy, m, K, dx, dxh, sx, sy) in enumerate(pre):
                if dones[j]:
                    continue
                active_ctrl = m > 0.0 and policy != "wuwei"
                u = (-k * xhs[j]) if active_ctrl else 0.0
                nx = xs[j] + (-a * xs[j] + b * u + dx) * dt + sx * zw
                if active_ctrl:
                    dy = xs[j] * dt + sy * zv
                    xhs[j] = xhs[j] + (-a * xhs[j] + b * u + dxh) * dt + K * (dy - xhs[j] * dt)
                xs[j] = nx
                if hold_steps == 0:
                    if nx <= 0.0:
                        hits[j] = s * dt
                        dones[j] = True
                        rem -= 1
                else:
                    sks[j] = (sks[j] + 1) if abs(nx) < eps else 0
                    if sks[j] >= hold_steps:
                        hits[j] = s * dt
                        dones[j] = True
                        rem -= 1
        for j, c in enumerate(pre):
            totals[c[0]] += hits[j]
            if not dones[j]:
                survs[c[0]] += 1
    for c in pre:
        out[c[0]] = (totals[c[0]] / n, survs[c[0]] / n)
    return out


def sim_1d_thold_crossover_single_pass(
    eps_list=(0.50, 0.75, 1.00),
    max_hold_time=0.25,
    m_active=5.0,
    a=1.0,
    b=1.0,
    k=3.0,
    sw=1.0,
    sv=1.0,
    lam=0.5625,
    x0=1.0,
    T_max=30.0,
    dt=0.005,
    n=4000,
    seed=303,
    use_np=True,
):
    """Computes CRN T_hold,c (where aware(m_active) crosses above wuwei) for all eps in eps_list
    simultaneously in ONE single trajectory pass (exact match to sim_1d_crn_batch(seed=303)).
    """
    steps = int(round(T_max / dt))
    max_k = max(2, int(round(max_hold_time / dt)))
    sdt = math.sqrt(dt)
    K_aw, _ = policy_params("aware", m_active, 0.0, a, sw, sv, lam)
    sx_ww = sw * sdt
    sx_aw = math.sqrt(sw * sw + lam * m_active) * sdt
    sy_aw = (sv / math.sqrt(m_active)) * sdt

    if use_np and HAS_NP:
        rng = np.random.default_rng(seed)
        n_eps = len(eps_list)
        act_idx = np.arange(n, dtype=np.int32)
        x_ww = np.full(n, x0, dtype=np.float64)
        x_aw = np.full(n, x0, dtype=np.float64)
        xh_aw = np.zeros(n, dtype=np.float64)
        sk_ww = np.zeros((n_eps, n), dtype=np.int32)
        sk_aw = np.zeros((n_eps, n), dtype=np.int32)
        max_sk_ww = np.zeros((n_eps, n), dtype=np.int32)
        max_sk_aw = np.zeros((n_eps, n), dtype=np.int32)
        sum_ww = np.zeros((n_eps, max_k + 1), dtype=np.float64)
        cnt_ww = np.zeros((n_eps, max_k + 1), dtype=np.int32)
        sum_aw = np.zeros((n_eps, max_k + 1), dtype=np.float64)
        cnt_aw = np.zeros((n_eps, max_k + 1), dtype=np.int32)

        chunk_sz = 200
        z_blk = None
        dt_a = 1.0 - a * dt
        for s in range(1, steps + 1):
            if act_idx.shape[0] == 0:
                break
            off = (s - 1) % chunk_sz
            if off == 0:
                z_blk = rng.standard_normal((min(chunk_sz, steps - s + 1), 2, n))
            zw = z_blk[off, 0, act_idx]
            zv = z_blk[off, 1, act_idx]
            x_ww = x_ww * dt_a + sx_ww * zw
            u_aw = (-k) * xh_aw
            nx_aw = x_aw * dt_a + (b * u_aw) * dt + sx_aw * zw
            dy_err = (x_aw - xh_aw) * dt + sy_aw * zv
            xh_aw = xh_aw * dt_a + (b * u_aw) * dt + K_aw * dy_err
            x_aw = nx_aw
            t_now = s * dt
            if s == 1:
                eps_col = np.array(eps_list, dtype=np.float64)[:, None]
            sk_ww += 1
            sk_ww *= (np.abs(x_ww)[None, :] < eps_col)
            new_w = (sk_ww > max_sk_ww) & (sk_ww <= max_k)
            if new_w.any():
                ew_i, col_i = np.nonzero(new_w)
                ks = sk_ww[ew_i, col_i]
                np.add.at(sum_ww, (ew_i, ks), t_now)
                np.add.at(cnt_ww, (ew_i, ks), 1)
                max_sk_ww[ew_i, col_i] = ks
            sk_aw += 1
            sk_aw *= (np.abs(x_aw)[None, :] < eps_col)
            new_a = (sk_aw > max_sk_aw) & (sk_aw <= max_k)
            if new_a.any():
                ea_i, col_i = np.nonzero(new_a)
                ks = sk_aw[ea_i, col_i]
                np.add.at(sum_aw, (ea_i, ks), t_now)
                np.add.at(cnt_aw, (ea_i, ks), 1)
                max_sk_aw[ea_i, col_i] = ks
            if s % 16 == 0:
                keep = ~(np.all(max_sk_ww >= max_k, axis=0) & np.all(max_sk_aw >= max_k, axis=0))
                if not keep.all():
                    act_idx = act_idx[keep]
                    x_ww = x_ww[keep]
                    x_aw = x_aw[keep]
                    xh_aw = xh_aw[keep]
                    sk_ww = sk_ww[:, keep]
                    sk_aw = sk_aw[:, keep]
                    max_sk_ww = max_sk_ww[:, keep]
                    max_sk_aw = max_sk_aw[:, keep]

        res_tc = {}
        for ei, ep in enumerate(eps_list):
            mw = (sum_ww[ei, 1:] + (n - cnt_ww[ei, 1:]) * T_max) / n
            ma = (sum_aw[ei, 1:] + (n - cnt_aw[ei, 1:]) * T_max) / n
            diffs = ma - mw
            tc_val = -1.0
            min_ki = max(1, int(round(0.06 / dt)))
            for ki_idx in range(min_ki, len(diffs)):
                d0, d1 = float(diffs[ki_idx - 1]), float(diffs[ki_idx])
                if d0 < 0.0 <= d1:
                    t0 = ki_idx * dt
                    tc_val = t0 + ((-d0) / max(1e-12, d1 - d0)) * dt
                    break
            res_tc[ep] = tc_val
        return res_tc

    rng = random.Random(seed)
    g = rng.gauss
    n_eps = len(eps_list)
    sum_ww = [[0.0] * (max_k + 1) for _ in range(n_eps)]
    sum_aw = [[0.0] * (max_k + 1) for _ in range(n_eps)]
    for _ in range(n):
        xw, xa, xha = x0, x0, 0.0
        skw = [0] * n_eps
        ska = [0] * n_eps
        mskw = [0] * n_eps
        mska = [0] * n_eps
        hw = [[T_max] * (max_k + 1) for _ in range(n_eps)]
        ha = [[T_max] * (max_k + 1) for _ in range(n_eps)]
        rem_pairs = 2 * n_eps
        for s in range(1, steps + 1):
            if rem_pairs == 0:
                break
            zw = g(0.0, 1.0)
            zv = g(0.0, 1.0)
            xw = xw + (-a * xw) * dt + sx_ww * zw
            ua = -k * xha
            nxa = xa + (-a * xa + b * ua) * dt + sx_aw * zw
            dya = xa * dt + sy_aw * zv
            xha = xha + (-a * xha + b * ua) * dt + K_aw * (dya - xha * dt)
            xa = nxa
            t_now = s * dt
            for ei, ep in enumerate(eps_list):
                if mskw[ei] < max_k:
                    skw[ei] = (skw[ei] + 1) if abs(xw) < ep else 0
                    if skw[ei] > mskw[ei]:
                        mskw[ei] = skw[ei]
                        hw[ei][skw[ei]] = t_now
                        if mskw[ei] == max_k:
                            rem_pairs -= 1
                if mska[ei] < max_k:
                    ska[ei] = (ska[ei] + 1) if abs(xa) < ep else 0
                    if ska[ei] > mska[ei]:
                        mska[ei] = ska[ei]
                        ha[ei][ska[ei]] = t_now
                        if mska[ei] == max_k:
                            rem_pairs -= 1
        for ei in range(n_eps):
            for ki_idx in range(1, max_k + 1):
                sum_ww[ei][ki_idx] += hw[ei][ki_idx]
                sum_aw[ei][ki_idx] += ha[ei][ki_idx]
    res_tc = {}
    for ei, ep in enumerate(eps_list):
        diffs = [(sum_aw[ei][ki_idx] - sum_ww[ei][ki_idx]) / n for ki_idx in range(1, max_k + 1)]
        tc_val = -1.0
        min_ki = max(1, int(round(0.06 / dt)))
        for ki_idx in range(min_ki, len(diffs)):
            d0, d1 = diffs[ki_idx - 1], diffs[ki_idx]
            if d0 < 0.0 <= d1:
                tc_val = (ki_idx * dt) + ((-d0) / max(1e-12, d1 - d0)) * dt
                break
        res_tc[ep] = tc_val
    return res_tc


def sim_2d_proxy_hold(
    T_hold=1.0,
    eps=0.75,
    tau_z=0.0,
    a=1.0,
    beta=1.0,
    b=1.0,
    c=1.5,
    sw=1.0,
    sz=0.3,
    sv=1.0,
    mz=10.0,
    ki=3.0,
    x0=1.0,
    z0=0.0,
    T_max=30.0,
    dt=0.005,
    n=4000,
    seed=777,
    use_np=True,
):
    """2D somatic proxy aligned on (zw, zv) with sim_1d_crn_batch(seed) plus independent z_z,
    supporting sensor observation delay tau_z >= 0 via ring buffer.
    """
    _, _, _, k0, k1 = solve_2d_riccati(a, beta, c, sw, sz, sv, mz, dt=0.005, steps=6000)
    steps = int(round(T_max / dt))
    hold_steps = int(round(T_hold / dt))
    d_steps = int(round(tau_z / dt))
    sdt = math.sqrt(dt)
    nx_s, nz_s, ny_s = sw * sdt, sz * sdt, (sv / math.sqrt(mz)) * sdt

    if use_np and HAS_NP:
        rng_main = np.random.default_rng(seed)
        rng_z = np.random.default_rng(seed + 100000)
        x = np.full(n, x0, dtype=np.float64)
        z = np.full(n, z0, dtype=np.float64)
        xh = np.zeros(n, dtype=np.float64)
        zh = np.zeros(n, dtype=np.float64)
        streak = np.zeros(n, dtype=np.int32)
        bl = max(1, d_steps + 1)
        zbuf = np.full((bl, n), z0, dtype=np.float64) if d_steps > 0 else None
        ptr = 0
        sum_hit = 0.0
        cnt_hit = 0
        chunk_sz = 200
        zm_blk = None
        zz_blk = None
        dt_a = 1.0 - a * dt
        dt_beta = 1.0 - beta * dt
        for s in range(1, steps + 1):
            m_rem = x.shape[0]
            if m_rem == 0:
                break
            off = (s - 1) % chunk_sz
            if off == 0:
                rem_s = min(chunk_sz, steps - s + 1)
                zm_blk = rng_main.standard_normal((rem_s, 2, n))
                zz_blk = rng_z.standard_normal((rem_s, n))
            # Note: original code sliced rng_main.standard_normal(n)[act], so track act_idx!
            if s == 1:
                act_idx = np.arange(n, dtype=np.int32)
            if d_steps > 0:
                zbuf[ptr, act_idx] = z
                za_obs = zbuf[(ptr - d_steps) % bl, act_idx]
                ptr = (ptr + 1) % bl
            else:
                za_obs = z
            zw = zm_blk[off, 0, act_idx]
            zv = zm_blk[off, 1, act_idx]
            zz = zz_blk[off, act_idx]
            u = (-ki) * xh
            inn = (za_obs - zh) * dt + ny_s * zv
            nx = x * dt_a + (b * u) * dt + nx_s * zw
            nz = z * dt_beta + (c * x) * dt + nz_s * zz
            nxh = xh * dt_a + (b * u) * dt + k0 * inn
            nzh = zh * dt_beta + (c * xh) * dt + k1 * inn
            x, z, xh, zh = nx, nz, nxh, nzh
            streak += 1
            streak *= (np.abs(nx) < eps)
            if s < hold_steps:
                continue
            reached = streak >= hold_steps
            if reached.any():
                n_hit = int(reached.sum())
                sum_hit += n_hit * (s * dt)
                cnt_hit += n_hit
                if cnt_hit == n:
                    break
                keep = ~reached
                act_idx = act_idx[keep]
                x = x[keep]
                z = z[keep]
                xh = xh[keep]
                zh = zh[keep]
                streak = streak[keep]
        n_surv = n - cnt_hit
        return (sum_hit + n_surv * T_max) / n, n_surv / n

    rng_main = random.Random(seed)
    rng_z = random.Random(seed + 100000)
    gm, gz = rng_main.gauss, rng_z.gauss
    tot_t = 0.0
    surv = 0
    bl = max(1, d_steps + 1)
    for _ in range(n):
        x, z, xh, zh = x0, z0, 0.0, 0.0
        zbuf = [z0] * bl if d_steps > 0 else None
        ptr = 0
        st = 0
        t_hit = T_max
        finished = False
        for s in range(1, steps + 1):
            if d_steps > 0:
                zbuf[ptr] = z
                z_obs = zbuf[(ptr - d_steps) % bl]
                ptr = (ptr + 1) % bl
            else:
                z_obs = z
            zw = gm(0.0, 1.0)
            zv = gm(0.0, 1.0)
            zz = gz(0.0, 1.0)
            u = -ki * xh
            inn = (z_obs - zh) * dt + ny_s * zv
            nx = x + (-a * x + b * u) * dt + nx_s * zw
            nz = z + (-beta * z + c * x) * dt + nz_s * zz
            nxh = xh + (-a * xh + b * u) * dt + k0 * inn
            nzh = zh + (-beta * zh + c * xh) * dt + k1 * inn
            x, z, xh, zh = nx, nz, nxh, nzh
            st = (st + 1) if abs(x) < eps else 0
            if st >= hold_steps:
                t_hit = s * dt
                finished = True
                break
        tot_t += t_hit
        if not finished:
            surv += 1
    return tot_t / n, surv / n



def sim_2d_proxy_hold_multi(
    tau_list=(0.0, 1.20, 2.00),
    T_hold=1.0,
    eps=0.75,
    a=1.0,
    beta=1.0,
    b=1.0,
    c=1.5,
    sw=1.0,
    sz=0.3,
    sv=1.0,
    mz=10.0,
    ki=3.0,
    x0=1.0,
    z0=0.0,
    T_max=30.0,
    dt=0.005,
    n=4000,
    seed=304,
    use_np=True,
):
    """Evaluates multiple tau_z values on the identical (zw, zv, zz) CRN stream in one pass."""
    if not (use_np and HAS_NP):
        return {tz: sim_2d_proxy_hold(T_hold, eps, tz, a, beta, b, c, sw, sz, sv, mz, ki, x0, z0, T_max, dt, n, seed, False) for tz in tau_list}
    _, _, _, k0, k1 = solve_2d_riccati(a, beta, c, sw, sz, sv, mz, dt=0.005, steps=6000)
    steps = int(round(T_max / dt))
    hold_steps = int(round(T_hold / dt))
    sdt = math.sqrt(dt)
    nx_s, nz_s, ny_s = sw * sdt, sz * sdt, (sv / math.sqrt(mz)) * sdt
    rng_main = np.random.default_rng(seed)
    rng_z = np.random.default_rng(seed + 100000)
    sts = []
    for tz in tau_list:
        ds = int(round(tz / dt))
        bl = max(1, ds + 1)
        sts.append([
            tz, ds, bl, 0,
            np.arange(n, dtype=np.int32),
            np.full(n, x0, dtype=np.float64),
            np.full(n, z0, dtype=np.float64),
            np.zeros(n, dtype=np.float64),
            np.zeros(n, dtype=np.float64),
            np.zeros(n, dtype=np.int32),
            np.full((bl, n), z0, dtype=np.float64) if ds > 0 else None,
            0.0, 0,
        ])
    active = list(sts)
    chunk_sz = 200
    zm_blk = zz_blk = None
    dt_a, dt_beta = 1.0 - a * dt, 1.0 - beta * dt
    for s in range(1, steps + 1):
        if not active:
            break
        off = (s - 1) % chunk_sz
        if off == 0:
            rem_s = min(chunk_sz, steps - s + 1)
            zm_blk = rng_main.standard_normal((rem_s, 2, n))
            zz_blk = rng_z.standard_normal((rem_s, n))
        zw_f, zv_f, zz_f = zm_blk[off, 0], zm_blk[off, 1], zz_blk[off]
        still = []
        for st in active:
            ds, bl, ptr, idx_a, x, z, xh, zh, sk, zbuf = st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9], st[10]
            if ds > 0:
                zbuf[ptr, idx_a] = z
                za_obs = zbuf[(ptr - ds) % bl, idx_a]
                st[3] = (ptr + 1) % bl
            else:
                za_obs = z
            u = (-ki) * xh
            inn = (za_obs - zh) * dt + ny_s * zv_f[idx_a]
            nx = x * dt_a + (b * u) * dt + nx_s * zw_f[idx_a]
            nz = z * dt_beta + (c * x) * dt + nz_s * zz_f[idx_a]
            st[7] = xh * dt_a + (b * u) * dt + k0 * inn
            st[8] = zh * dt_beta + (c * xh) * dt + k1 * inn
            st[5], st[6] = nx, nz
            sk += 1
            sk *= (np.abs(nx) < eps)
            if s >= hold_steps:
                reached = sk >= hold_steps
                if reached.any():
                    n_hit = int(reached.sum())
                    st[11] += n_hit * (s * dt)
                    st[12] += n_hit
                    if st[12] == n:
                        continue
                    keep = ~reached
                    st[4] = idx_a[keep]
                    st[5] = nx[keep]
                    st[6] = nz[keep]
                    st[7] = st[7][keep]
                    st[8] = st[8][keep]
                    st[9] = sk[keep]
            still.append(st)
        active = still
    return {st[0]: ((st[11] + (n - st[12]) * T_max) / n, (n - st[12]) / n) for st in sts}


def analitik_asymptotic_and_2d_checks(a=1.0, b=1.0, k=3.0, sw=1.0, sv=1.0, lam=0.5625):
    """Analitik checks: (1) Var_n0/Var_aw non-monotonic hump (peak ~1.445 near m=33.25) -> 1 as m->inf;
    (2) Exact 2D proxy orthogonality identity Var_x^2B = V_0 - (bk/a)*Var_xh^2B < V_0.
    """
    r15 = exact_lyapunov_2x2(15.0, "naive_lam0", a, b, k, sw, sv, lam)[0] / exact_lyapunov_2x2(15.0, "aware", a, b, k, sw, sv, lam)[0]
    r33 = exact_lyapunov_2x2(33.2529, "naive_lam0", a, b, k, sw, sv, lam)[0] / exact_lyapunov_2x2(33.2529, "aware", a, b, k, sw, sv, lam)[0]
    r1e6 = exact_lyapunov_2x2(1e6, "naive_lam0", a, b, k, sw, sv, lam)[0] / exact_lyapunov_2x2(1e6, "aware", a, b, k, sw, sv, lam)[0]
    v_aw_1e6_per_m = exact_lyapunov_2x2(1e6, "aware", a, b, k, sw, sv, lam)[0] / 1e6
    lead_exact = lam / (2.0 * (a + b * k))
    p00, _, _, _, _ = solve_2d_riccati(a=a, beta=1.0, c=1.5, sw=sw, sz=0.3, sv=sv, mz=10.0, dt=0.005, steps=6000)
    v0 = (sw * sw) / (2.0 * a)
    vx_2d_orth = (a * v0 + b * k * p00) / (a + b * k)
    return r15, r33, r1e6, v_aw_1e6_per_m, lead_exact, vx_2d_orth, v0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["auto", "full", "stdlib"], default="auto")
    args = ap.parse_args()
    use_np = (args.mode == "full" and HAS_NP) or (args.mode == "auto" and HAS_NP)
    n, dt = (4000, 0.005) if use_np else (250, 0.02)
    print(f"Backend={'full-numpy' if use_np else 'stdlib'} n={n} dt={dt} El=1.50 k=3.0 (CRN es-tohumlu)")

    # [Teorem 1 & Teorem 2] Kesin Analitik / 2x2 Lyapunov degerleri
    v0_base = 0.5
    m_star_r1 = bisect_scalar(
        lambda m: (0.0625 - (riccati_K(m, lam=0.0625) / m) ** 2) / (2.0 + 2.0 * riccati_K(m, lam=0.0625)) + 0.0625 / 6.0,
        1e-4, 50.0, tol=1e-9,
    )
    v_r1_opt = exact_lyapunov_2x2(m_star_r1, "aware", k=3.0, lam=0.0625)[0]
    v_r2b_m10 = exact_lyapunov_2x2(10.0, "aware", k=0.5, lam=0.1225)[0]
    v_r3_m10 = exact_lyapunov_2x2(10.0, "aware", k=10.0, lam=0.5625)[0]
    v_t2_k10_aw = exact_lyapunov_2x2(15.0, "aware", k=10.0, lam=0.5625)[0]
    v_t2_k10_n0 = exact_lyapunov_2x2(15.0, "naive_lam0", k=10.0, lam=0.5625)[0]
    v_t2_k3_aw = exact_lyapunov_2x2(15.0, "aware", k=3.0, lam=0.5625)[0]
    v_t2_k3_n0 = exact_lyapunov_2x2(15.0, "naive_lam0", k=3.0, lam=0.5625)[0]
    print(f"[Teorem 1] Rejim I m*={m_star_r1:.4f} (V={v_r1_opt:.4f}) | m=10 Rejim IIb V={v_r2b_m10:.4f} "
          f"({(v_r2b_m10/v0_base-1)*100:+.1f}%), Rejim III V={v_r3_m10:.4f} ({(v_r3_m10/v0_base-1)*100:+.1f}%)")
    print(f"[Teorem 2 m_max=15] k=10: aware={v_t2_k10_aw:.4f} ({v_t2_k10_aw/v0_base:.2f} V0), "
          f"naive_lam0={v_t2_k10_n0:.4f} ({v_t2_k10_n0/v0_base:.2f} V0) | "
          f"k=3: aware={v_t2_k3_aw:.4f} ({v_t2_k3_aw/v0_base:.2f} V0), "
          f"naive_lam0={v_t2_k3_n0:.4f} ({v_t2_k3_n0/v0_base:.2f} V0)")

    # [Analitik-Filtre & Spektral 1F1]
    v_aw5, _, _, _ = exact_lyapunov_2x2(5.0, "aware")
    v_n05, _, _, _ = exact_lyapunov_2x2(5.0, "naive_lam0")
    e_aw5 = exact_steady_mean(5.0, 1.0, "aware")
    e_nd5 = exact_steady_mean(5.0, 1.0, "naive_drift")
    e_n05 = exact_steady_mean(5.0, 1.0, "naive_lam0")
    print(f"[Analitik-Filtre m=5] Var_aw={v_aw5:.4f}, Var_n0={v_n05:.4f} ({(v_n05/v_aw5-1)*100:+.2f}%) | "
          f"E[x]_aw={e_aw5:.4f}, E[x]_nd={e_nd5:.4f}, E[x]_n0={e_n05:.4f} (n0/nd={e_n05/e_nd5:.3f}x)")

    r50, _, l1_50, lb50, kr50 = dirichlet_and_kramers_rates(5.0, 0.50, "aware")
    r75, _, l1_75, lb75, kr75 = dirichlet_and_kramers_rates(5.0, 0.75, "aware")
    r100, _, l1_100, lb100, kr100 = dirichlet_and_kramers_rates(5.0, 1.00, "aware")
    r_max_grid, _, l1_rmax, lb_rmax, kr_rmax = dirichlet_and_kramers_rates(0.0, 1.00, "aware")
    r_min_aw, _, l1_aw_min, _, kr_aw_min = dirichlet_and_kramers_rates(10.0, 0.50, "aware")
    r_min_n0, _, l1_n0_min, _, kr_n0_min = dirichlet_and_kramers_rates(10.0, 0.50, "naive_lam0")
    err_sqrt2_pct = abs(lb_rmax - l1_rmax) / l1_rmax * 100.0
    q_r15 = 2.0 * exact_ou_dirichlet_q(1.5)
    box_r15 = (math.pi * math.pi) / (4.0 * 2.25) + 0.25 * 2.25 * (1.0 / 3.0 - 2.0 / (math.pi * math.pi)) - 0.5
    err_r15_pct = abs(box_r15 - q_r15) / q_r15 * 100.0
    print(f"[Analitik-Spektral m=5] eps=0.50: r={r50:.3f}, lam1={l1_50:.3f}, lam_box={lb50:.3f}, Kr={kr50:.3f} | "
          f"eps=0.75: r={r75:.3f}, lam1={l1_75:.3f}, lam_box={lb75:.3f}, Kr={kr75:.3f} | "
          f"eps=1.00: r={r100:.3f}, lam1={l1_100:.3f}, lam_box={lb100:.3f}, Kr={kr100:.3f}")
    print(f"[Analitik-1F1-Sinir] err(r=sqrt(2))={err_sqrt2_pct:.4f}% (<0.08%), err(r=1.5)={err_r15_pct:.4f}% (<0.13%) | "
          f"aware r in [{r_min_aw:.4f}, {r_max_grid:.4f}] (lam1/Kr={l1_rmax/kr_rmax:.2f}x..{l1_aw_min/kr_aw_min:.2f}x) | "
          f"naive_lam0 r_min={r_min_n0:.4f} (lam1/Kr maks {l1_n0_min/kr_n0_min:.2f}x)")

    # [Analitik OU MFPT, BGK Sabiti & Gecikmeli 2B Parseval Esigi]
    ou_mfpt_m0 = exact_ou_mfpt_to_zero(1.0, 1.0, 1.0)
    bgk_c = bgk_constant_stdlib()
    _, _, _, k0_2d, k1_2d = solve_2d_riccati(dt=0.001, steps=30000)
    tau_zc_exact = bisect_scalar(
        lambda t: parseval_2d_proxy_delay_var(t, k0_2d, k1_2d, w_max=500.0, n_pts=4001, with_tail=True) - v0_base,
        0.50, 1.10, tol=1e-5,
    )
    tau_zc_notail500 = bisect_scalar(
        lambda t: parseval_2d_proxy_delay_var(t, k0_2d, k1_2d, w_max=500.0, n_pts=4001, with_tail=False) - v0_base,
        0.50, 1.10, tol=1e-5,
    )
    m_match = (k0_2d + 1.0) ** 2 - 1.0
    tau_1d_match = bisect_scalar(
        lambda t: parseval_1d_delay_var(t, m_match, lam=0.0, w_max=500.0, n_pts=4001, with_tail=True) - v0_base,
        0.40, 1.00, tol=1e-5,
    )
    tau_1d_r1_m5 = bisect_scalar(lambda t: exact_1d_delay_var_2x2(t, 5.0) - v0_base, 0.05, 0.50, tol=1e-10)
    tau_1d_r1_m1 = bisect_scalar(lambda t: exact_1d_delay_var_2x2(t, 1.0) - v0_base, 0.20, 0.60, tol=1e-10)
    tau_1d_r1_m05 = bisect_scalar(lambda t: exact_1d_delay_var_2x2(t, 0.5) - v0_base, 0.30, 0.60, tol=1e-10)
    tau_1d_r1_m001 = bisect_scalar(lambda t: exact_1d_delay_var_2x2(t, 0.01) - v0_base, 0.45, 0.60, tol=1e-10)
    tau_1d_r1_lim = delayed_1d_zero_limit_threshold(0.50, 0.75)
    pv_m05_diff = abs(exact_1d_delay_var_2x2(tau_1d_r1_m05, 0.5) - parseval_1d_delay_var(tau_1d_r1_m05, 0.5, lam=0.0625))
    print(f"[Analitik-Sabitler] OU_MFPT(m=0)={ou_mfpt_m0:.6f}, BGK_c={bgk_c:.6f} | "
          f"Parseval alpha*tau_z,c={tau_zc_exact:.6f} (kesik_w500={tau_zc_notail500:.4f}, "
          f"1B_eslenmis={tau_1d_match:.4f}, net_2B=+{(tau_zc_exact/tau_1d_match-1)*100:.1f}%)")
    print(f"[Analitik-1B-Gecikme Rejim I] tau_c(5)={tau_1d_r1_m5:.6f}, tau_c(1)={tau_1d_r1_m1:.6f}, "
          f"tau_c(0.5)={tau_1d_r1_m05:.6f} (>0.47), tau_c(0.01)={tau_1d_r1_m001:.6f} -> sup=ln(12/7)={tau_1d_r1_lim:.6f}")

    # [Rejim A] Rev. 3 taban (mu_a=0, T_hold=0)
    res_a = sim_1d_crn_batch(
        [("wuwei", "wuwei", 0.0, 0.0), ("aw5", "aware", 5.0, 0.0), ("n05", "naive_lam0", 5.0, 0.0), ("aw10", "aware", 10.0, 0.0)],
        T_hold=0.0, n=n, dt=dt, seed=101, use_np=use_np,
    )
    print(f"[Rejim A] mu_a=0, T_hold=0: wuwei={res_a['wuwei'][0]:.3f}, aw5={res_a['aw5'][0]:.3f}, "
          f"n05={res_a['n05'][0]:.3f}, aw10={res_a['aw10'][0]:.3f}")

    # [Rejim B] Saf +mu_a*m suruklenmesi (T_hold=0, m=5) ve tek-gecis izgarali mu_a,c esikleri
    grid_b_configs = [
        ("wuwei", "wuwei", 0.0, 0.0),
        ("aw_050", "aware", 5.0, 0.50),
        ("nd_050", "naive_drift", 5.0, 0.50),
        ("n0_050", "naive_lam0", 5.0, 0.50),
        ("aw_100", "aware", 5.0, 1.00),
        ("nd_100", "naive_drift", 5.0, 1.00),
        ("n0_100", "naive_lam0", 5.0, 1.00),
    ]
    mu_grids = {
        "aware": [0.75, 0.80],
        "naive_drift": [0.47, 0.52],
        "naive_lam0": [0.33, 0.37],
    }
    for pol, mus in mu_grids.items():
        for mv in mus:
            grid_b_configs.append((f"g_{pol}_{mv:.4f}", pol, 5.0, mv))
    res_b = sim_1d_crn_batch(grid_b_configs, T_hold=0.0, n=n, dt=dt, seed=202, use_np=use_np)
    ww_b = res_b["wuwei"][0]
    mu_c_vals = {}
    for pol, mus in mu_grids.items():
        mc_est = -1.0
        for idx in range(1, len(mus)):
            d0 = res_b[f"g_{pol}_{mus[idx - 1]:.4f}"][0] - ww_b
            d1 = res_b[f"g_{pol}_{mus[idx]:.4f}"][0] - ww_b
            if d0 < 0.0 <= d1:
                mc_est = mus[idx - 1] + ((-d0) / max(1e-12, d1 - d0)) * (mus[idx] - mus[idx - 1])
                break
        mu_c_vals[pol] = mc_est
    print(f"[Rejim B] T_hold=0, m=5: wuwei={res_b['wuwei'][0]:.3f} | "
          f"mu=0.50(aw={res_b['aw_050'][0]:.3f}, nd={res_b['nd_050'][0]:.3f}, n0={res_b['n0_050'][0]:.3f}) | "
          f"mu=1.00(aw={res_b['aw_100'][0]:.3f}, nd={res_b['nd_100'][0]:.3f}, n0={res_b['n0_100'][0]:.3f})")
    print(f"[Esik mu_a,c (seed=202)] aware={mu_c_vals['aware']:.4f} > naive_drift={mu_c_vals['naive_drift']:.4f} > naive_lam0={mu_c_vals['naive_lam0']:.4f}")

    # [Rejim C] Saf band-tutma (mu_a=0, eps=0.75, T_hold=0.50 ve 1.00) ve tek-gecis T_hold,c
    res_c5 = sim_1d_crn_batch(
        [("wuwei", "wuwei", 0.0, 0.0), ("aw5", "aware", 5.0, 0.0), ("n05", "naive_lam0", 5.0, 0.0)],
        T_hold=0.50, eps=0.75, n=n, dt=dt, seed=303, use_np=use_np,
    )
    px_c5 = sim_2d_proxy_hold(T_hold=0.50, eps=0.75, n=n, dt=dt, seed=303, use_np=use_np)
    res_c1 = sim_1d_crn_batch(
        [("wuwei", "wuwei", 0.0, 0.0), ("aw5", "aware", 5.0, 0.0), ("n05", "naive_lam0", 5.0, 0.0)],
        T_hold=1.00, eps=0.75, n=n, dt=dt, seed=304, use_np=use_np,
    )
    px_304_all = sim_2d_proxy_hold_multi((0.0, 1.20, 2.00), T_hold=1.00, eps=0.75, n=n, dt=dt, seed=304, use_np=use_np)
    px_c1 = px_304_all[0.0]
    th_c_map = sim_1d_thold_crossover_single_pass(
        eps_list=(0.50, 0.75, 1.00), max_hold_time=0.26, n=n, dt=dt, seed=303, use_np=use_np,
    )
    print(f"[Rejim C1] T_hold=0.50, eps=0.75: proxy={px_c5[0]:.3f}, wuwei={res_c5['wuwei'][0]:.3f}, "
          f"aw5={res_c5['aw5'][0]:.3f} ({res_c5['aw5'][1]*100:.1f}%), n05={res_c5['n05'][0]:.3f} ({res_c5['n05'][1]*100:.1f}%)")
    print(f"[Rejim C2] T_hold=1.00, eps=0.75: proxy={px_c1[0]:.3f}, wuwei={res_c1['wuwei'][0]:.3f}, "
          f"aw5={res_c1['aw5'][0]:.3f} ({res_c1['aw5'][1]*100:.1f}%), n05={res_c1['n05'][0]:.3f} ({res_c1['n05'][1]*100:.1f}%)")
    print(f"[Esik T_hold,c (seed=303)] eps=0.50 -> {th_c_map[0.50]:.4f}, eps=0.75 -> {th_c_map[0.75]:.4f}, eps=1.00 -> {th_c_map[1.00]:.4f}")

    # [Rejim D] Birlesik (mu_a=0.50, T_hold=0.50, eps=0.75, m=5)
    res_d = sim_1d_crn_batch(
        [
            ("wuwei", "wuwei", 0.0, 0.0),
            ("aw5", "aware", 5.0, 0.50),
            ("nd5", "naive_drift", 5.0, 0.50),
            ("n05", "naive_lam0", 5.0, 0.50),
        ],
        T_hold=0.50, eps=0.75, n=n, dt=dt, seed=404, use_np=use_np,
    )
    px_d = sim_2d_proxy_hold(T_hold=0.50, eps=0.75, n=n, dt=dt, seed=404, use_np=use_np)
    print(f"[Rejim D] mu_a=0.50, T_hold=0.50, eps=0.75, m=5: proxy={px_d[0]:.3f}, wuwei={res_d['wuwei'][0]:.3f}, "
          f"aw5={res_d['aw5'][0]:.3f} ({res_d['aw5'][1]*100:.1f}%), nd5={res_d['nd5'][0]:.3f} ({res_d['nd5'][1]*100:.1f}%), "
          f"n05={res_d['n05'][0]:.3f} ({res_d['n05'][1]*100:.1f}%)")

    # [Analitik-Asimptotik] m->inf Var_n0/Var_aw kubbesi ve 2B ortogonallik ozdesligi
    r15, r33, r1e6, v_per_m, lead_ex, vx_2d, v0_val = analitik_asymptotic_and_2d_checks()
    print(f"[Analitik-Asimptotik] Var_n0/Var_aw: m=15 -> {r15:.4f}, peak(m=33.25) -> {r33:.4f}, m=1e6 -> {r1e6:.5f} (limit=1, lead={v_per_m:.6f} vs {lead_ex:.6f})")
    print(f"[Analitik-2B-Ozdeslik] Var_x(proxy_2d)={vx_2d:.4f} < V_0={v0_val:.4f}")

    # [Karsi-Rejimler 1, 2, 3]
    res_cr1 = sim_1d_crn_batch([("ww", "wuwei", 0.0, 0.0), ("aw5", "aware", 5.0, 0.0)], T_hold=0.05, eps=0.75, n=n, dt=dt, seed=501, use_np=use_np)
    px_cr1 = sim_2d_proxy_hold(T_hold=0.05, eps=0.75, n=n, dt=dt, seed=501, use_np=use_np)
    res_cr2 = sim_1d_crn_batch([("ww", "wuwei", 0.0, 0.0), ("aw_opt", "aware", 5.199, 0.0)], T_hold=0.50, eps=0.75, lam=0.0625, n=n, dt=dt, seed=502, use_np=use_np)
    px_cr2 = sim_2d_proxy_hold(T_hold=0.50, eps=0.75, c=0.5, sz=1.0, n=n, dt=dt, seed=502, use_np=use_np)
    px_cr3_12 = px_304_all[1.20]
    px_cr3_20 = px_304_all[2.00]
    print(f"[Karsi-1 kisa T_hold=0.05] aw5={res_cr1['aw5'][0]:.3f} < proxy_2d={px_cr1[0]:.3f} < wuwei={res_cr1['ww'][0]:.3f}")
    print(f"[Karsi-2 Rejim I El=0.50] aw(m*=5.199)={res_cr2['aw_opt'][0]:.3f} < proxy_2d_zayif={px_cr2[0]:.3f} < wuwei={res_cr2['ww'][0]:.3f}")
    print(f"[Karsi-3 gecikmeli 2B T_hold=1.00] proxy(0)={px_c1[0]:.3f} < wuwei={res_c1['wuwei'][0]:.3f} < "
          f"proxy(tau_z=1.20)={px_cr3_12[0]:.3f} < proxy(tau_z=2.00)={px_cr3_20[0]:.3f}")

    checks = {
        "teorem1_ve_teorem2_analitik_uyum": (
            abs(m_star_r1 - 5.1995) < 1e-3
            and abs((v_r2b_m10 / v0_base - 1.0) * 100.0 - 73.8122) < 0.05
            and abs((v_r3_m10 / v0_base - 1.0) * 100.0 - 91.1474) < 0.05
            and abs(v_t2_k10_aw - 1.092005) < 1e-4
            and abs(v_t2_k10_n0 - 1.761364) < 1e-4
            and abs(v_t2_k3_aw - 1.726685) < 1e-4
            and abs(v_t2_k3_n0 - 2.417334) < 1e-4
        ),
        "analitik_naive_lam0_var_ve_ort_artar": (v_n05 > 1.20 * v_aw5) and (e_n05 > 1.30 * e_nd5),
        "analitik_m_inf_kubbe_ve_limit_1": (r33 > r15) and (r33 > 1.44) and (abs(r1e6 - 1.0) < 0.01) and (abs(v_per_m - lead_ex) < 1e-4),
        "analitik_2b_ortogonallik_var_kucuk_v0": vx_2d < v0_val,
        "analitik_kramers_reddi_ve_dirichlet_uyumu": (r100 < 1.5) and (kr50 < kr75 < kr100) and (lb50 > lb75 > lb100) and (kr100 < 0.30 * lb100),
        "kesin_1f1_dirichlet_hata_ve_izgara_siniri": (
            (err_sqrt2_pct < 0.08)
            and (0.12 < err_r15_pct < 0.13)
            and (abs(l1_aw_min / kr_aw_min - 41.79) < 0.1)
            and (abs(l1_n0_min / kr_n0_min - 64.25) < 0.1)
        ),
        "analitik_ou_mfpt_ve_bgk_sabiti": (abs(ou_mfpt_m0 - 1.14723711) < 1e-6) and (abs(bgk_c - 0.58259716) < 1e-6),
        "gecikmeli_1b_pencere_ln12_7_ve_m05": (
            abs(tau_1d_r1_m5 - 0.221834) < 1e-5
            and abs(tau_1d_r1_m1 - 0.419477) < 1e-5
            and (tau_1d_r1_m05 > 0.47023) and abs(tau_1d_r1_m05 - 0.470231) < 1e-5
            and (tau_1d_r1_m5 < tau_1d_r1_m1 < tau_1d_r1_m05 < tau_1d_r1_m001 < tau_1d_r1_lim)
            and abs(tau_1d_r1_lim - math.log(12.0 / 7.0)) < 1e-14
            and (pv_m05_diff < 5e-6)
        ),
        "gecikmeli_2b_vekil_parseval_esigi": (
            abs(tau_zc_exact - 0.815363) < 2e-4
            and abs(tau_zc_notail500 - 0.8227) < 1e-3
            and (tau_zc_exact > tau_1d_match + 0.08)
            and (tau_zc_exact > tau_1d_r1_lim + 0.27)
        ),
        "rev3_taban_gurultu_kisaltir": res_a["aw10"][0] < 0.5 * res_a["wuwei"][0],
        "rev3_taban_naive_lam0_gecikmesi": res_a["n05"][0] > res_a["aw5"][0],
        "drift_aware_mu050_halen_kisa": res_b["aw_050"][0] < res_b["wuwei"][0],
        "drift_aware_mu100_tersinir": res_b["aw_100"][0] > res_b["wuwei"][0],
        "drift_naive_lam0_en_erken_tersinir": (res_b["n0_050"][0] > res_b["wuwei"][0]) and (res_b["n0_050"][0] > res_b["nd_050"][0]),
        "crn_suruklenme_ve_thold_tersinme_esikleri": (
            (0.20 < mu_c_vals["naive_lam0"] < mu_c_vals["naive_drift"] < mu_c_vals["aware"] < 0.95)
            and all(0.04 < th_c_map[ep] < 0.30 for ep in (0.50, 0.75, 1.00))
        ),
        "saf_thold_tek_basina_uykusuzluk_tuzagi": (res_c5["aw5"][0] > 2.5 * res_c5["wuwei"][0]) and (res_c1["aw5"][0] > 5.0 * res_c1["wuwei"][0]) and (res_c5["n05"][0] >= res_c5["aw5"][0]),
        "birlesik_rejim_tam_siralama": px_d[0] < res_d["wuwei"][0] < res_d["aw5"][0] < res_d["nd5"][0] < res_d["n05"][0],
        "somatik_vekil_wuwei_ve_dogrudani_yener": (px_c1[0] < res_c1["wuwei"][0]) and (px_c1[0] < res_c1["aw5"][0]),
        "karsi_rejimler_2b_ustunlugunu_sinirlar": (res_cr1["aw5"][0] < px_cr1[0]) and (res_cr2["aw_opt"][0] < px_cr2[0]),
        "karsi_rejim3_gecikmeli_2b_vekil_wuweiye_yenilir": (
            (px_c1[0] < res_c1["wuwei"][0])
            and (px_cr3_12[0] > res_c1["wuwei"][0])
            and (px_cr3_20[0] > res_c1["wuwei"][0])
        ),
    }
    passed = sum(1 for ok in checks.values() if ok)
    print(f"\n=== DOGRULAMA KAPISI: {passed}/{len(checks)} PASS ===")
    for name, ok in checks.items():
        print(f"  [{'PASS' if ok else 'FAIL'}] {name}")
    if passed != len(checks):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
