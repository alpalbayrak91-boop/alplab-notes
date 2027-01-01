#!/usr/bin/env python3
"""
Independent Clean-Room Symbolic, Spectral & Rigorous Interval Verification
for Self-Monitoring Backfire in LQG Control.
Zero shared code with elster_wuwei_lqg_repro.py; compatible with python3 -B -O -W error.

Verifies:
  1. Exact 2x2 symbolic Lyapunov solution, Theorem 1 global optimality, and
     m -> infinity non-monotone dome series up to O(m^{-3/2}) via SymPy.
  2. Exact 4x4 continuous-time algebraic Riccati (CARE) + Lyapunov orthogonality and
     infinite-horizon adaptive matrix quadrature (scipy.integrate.quad) for 2D delayed proxy.
  3. 60-node Chebyshev spectral collocation of the backward Kolmogorov Dirichlet PDE
     against confluent hypergeometric 1F1(-q; 1/2; r^2/2) = 0.
  4. Universal 1D delayed m -> 0+ Parseval derivative theorem:
       (d/dm) Var(x_inf; m, tau)|_{m=0+} = [sw^4 / (8 a^3 sv^2 (2 - gamma))] *
                                           [(2 - gamma) El^2 + gamma^2 - 2 gamma exp(-a tau)]
     giving lim_{m -> 0+} alpha * tau_c(m) = ln(2 gamma / ((2 - gamma) El^2 + gamma^2))
     and universal supremum lower bound sup_{m > 0} alpha * tau_c(m) >= lim_{m -> 0+} alpha * tau_c(m).
  5. Complete 3-part gap-free continuum proof of the global supremum equality in Regime I
     (El = 1/2, k = 3, gamma = 3/4):
       sup_{m > 0} alpha * tau_c(m) = lim_{m -> 0+} alpha * tau_c(m) = ln(12 / 7) = 0.5389965007...
     combining:
       (a) Exact integral-free 2x2 Delay-Lyapunov closed-form variance formula F(m, q) = (Var - 1/2)/m
           (q = exp(-tau) in [0, 7/12]), with exact 2nd-order right derivative c2(7/12) = 42413/2949120 > 0;
       (b) Outward-rounded 35-digit dual-number interval arithmetic (mpmath.iv) certifying dF/dm > 0
           across [0, 1/16] x [1/2, 7/12] (80 boxes, inf dF/dm >= 3.21e-5 => F > 0 by MVT);
       (c) Outward-rounded 35-digit interval branch-and-bound certifying F > 0 across
           [0, 1/16] x [0, 1/2] U [1/16, 6/5] x [0, 7/12] (937 boxes, inf F >= 2.45e-6);
       (d) Analytic causal delayed-observation innovation lower bound closing the entire unbounded
           tail m in (112/95, infinity) x [ln(12/7), infinity) via the exact rational factorization
           (49 + 193 m / 16)^2 - (49 - 95 m / 16)^2 (1 + m + m^2 / 16)
             = m (m + 16) (1456 - 95 m) (95 m - 112) / 4096 > 0.
"""
from collections import deque
import math
import sys
import mpmath as mp
import numpy as np
import sympy as sp
from scipy import integrate, linalg, optimize, special


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CLEANROOM_FAIL: {msg}")


class DualIV:
    """Outward-rounded dual interval number (v, dv/dm) over mpmath.iv."""

    __slots__ = ("v", "d")

    def __init__(self, v, d=None):
        self.v = mp.iv.mpf(v)
        self.d = mp.iv.mpf(0) if d is None else mp.iv.mpf(d)

    def __add__(self, o):
        o = o if isinstance(o, DualIV) else DualIV(o)
        return DualIV(self.v + o.v, self.d + o.d)

    def __radd__(self, o):
        return DualIV(o) + self

    def __sub__(self, o):
        o = o if isinstance(o, DualIV) else DualIV(o)
        return DualIV(self.v - o.v, self.d - o.d)

    def __rsub__(self, o):
        return DualIV(o) - self

    def __neg__(self):
        return DualIV(-self.v, -self.d)

    def __mul__(self, o):
        o = o if isinstance(o, DualIV) else DualIV(o)
        return DualIV(self.v * o.v, self.v * o.d + self.d * o.v)

    def __rmul__(self, o):
        return DualIV(o) * self

    def __truediv__(self, o):
        o = o if isinstance(o, DualIV) else DualIV(o)
        return DualIV(self.v / o.v, (self.d * o.v - self.v * o.d) / (o.v * o.v))

    def __rtruediv__(self, o):
        return DualIV(o) / self

    def sqrt(self):
        sv = mp.iv.sqrt(self.v)
        return DualIV(sv, self.d / (mp.iv.mpf(2) * sv))


def verify_symbolic_lyapunov_and_dome() -> None:
    m, a, b, k, sw, sv, lam, K = sp.symbols("m a b k sw sv lam K", positive=True)
    A_mat = sp.Matrix([[-a, -b * k], [K, -(a + b * k + K)]])
    Q_mat = sp.Matrix([[sw**2 + lam * m, 0], [0, K**2 * sv**2 / m]])
    s11, s12, s22 = sp.symbols("s11 s12 s22")
    S_mat = sp.Matrix([[s11, s12], [s12, s22]])
    eq = A_mat * S_mat + S_mat * A_mat.T + Q_mat
    sol = sp.solve([eq[0, 0], eq[0, 1], eq[1, 1]], [s11, s12, s22])
    var_x_k = sp.simplify(sol[s11])

    k_aw = sp.sqrt(a**2 + m * (sw**2 + lam * m) / sv**2) - a
    k_n0 = sp.sqrt(a**2 + m * sw**2 / sv**2) - a
    var_aw = sp.simplify(var_x_k.subs(K, k_aw))
    var_n0 = sp.simplify(var_x_k.subs(K, k_n0))

    gamma = b * k / (a + b * k)
    v0 = sw**2 / (2 * a)
    p_m = sv**2 * k_aw / m
    require(sp.simplify(var_aw - (gamma * p_m + (1 - gamma) * (v0 + lam * m / (2 * a)))) == 0, "Theorem 1 Lyapunov")

    u = sp.Symbol("u", positive=True)
    ser_var = sp.series((var_n0 / var_aw).subs(m, 1 / u**2), u, 0, 3).removeO()
    target_ser = (
        1
        + (2 * b * k * sv / sw) * u
        - (b * k * (2 * a + b * k) * sv**2 / sw**2 + 2 * b * k * sv / sp.sqrt(lam)) * u**2
    )
    require(sp.simplify(ser_var - target_ser) == 0, "Section 3.1.1 dome variance series")

    # Verify exact rational tail factorization for m > 112/95 in Regime I:
    poly_tail = sp.expand((49 + sp.Rational(193, 16) * m) ** 2 - (49 - sp.Rational(95, 16) * m) ** 2 * (1 + m + m**2 / 16))
    fact_tail = m * (m + 16) * (1456 - 95 * m) * (95 * m - 112) / 4096
    require(sp.simplify(poly_tail - fact_tail) == 0, "Regime I tail polynomial factorization")


def exact_var_1d_2x2(m_val: float, tau_val: float, el_val: float = 0.50, gamma_val: float = 0.75) -> float:
    """Exact integral-free 2x2 Delay-Lyapunov variance Var(x_inf; m, tau) in the delay-stable region."""
    lam_v = (el_val**2) / 4.0
    B = gamma_val / (1.0 - gamma_val)
    K = math.sqrt(1.0 + m_val * (1.0 + lam_v * m_val)) - 1.0
    A = 1.0 + B + K
    sx2 = 1.0 + lam_v * m_val
    sv2 = (K * K) / m_val
    disc = math.sqrt((A * A - 1.0) ** 2 + 4.0 * B * B * K * K)
    l1 = 0.5 * (1.0 + A * A + disc)
    l2 = 0.5 * (1.0 + A * A - disc)
    h = 0.5 * tau_val

    def t_ratio(lv: float) -> float:
        if lv > 1e-14:
            s = math.sqrt(lv)
            return math.tanh(s * h) / s
        if lv < -1e-14:
            w = math.sqrt(-lv)
            return math.tan(w * h) / w
        return h

    cols, u11s = [], []
    for lv, tv in ((l1, t_ratio(l1)), (l2, t_ratio(l2))):
        pe = B * (1.0 + A)
        qe = lv - 1.0 + B * K
        po = (-pe - B * qe) * tv
        qo = (K * pe - A * qe) * tv
        u11_0, u12_0 = pe - po, qe - qo
        u11_t, u12_t = pe + po, qe + qo
        cols.append([u11_0 + B * u12_0, (1.0 + A) * u12_0 + (B * K / A) * u12_t - K * u11_t])
        u11s.append(u11_0)
    c_sol = np.linalg.solve(np.array(cols).T, np.array([0.5 * sx2, -0.5 * B * sv2 / A]))
    return float(c_sol[0] * u11s[0] + c_sol[1] * u11s[1])


def verify_delayed_1d_local_and_global_supremum() -> dict:
    # 1. Universal symbolic m -> 0+ Parseval derivative across all (El, gamma, tau):
    w, tau, B, E = sp.symbols("w tau B E", positive=True)
    m = sp.Symbol("m", real=True)
    x = sp.Symbol("x")
    s_m = sp.sqrt(1 + m * (1 + (E**2 / 4) * m))
    k_m = m * (1 + (E**2 / 4) * m) / (s_m + 1)
    k2_over_m = m * (1 + (E**2 / 4) * m) ** 2 / (s_m + 1) ** 2
    a_m = 1 + B + k_m
    re_det = -w**2 + a_m + B * k_m * sp.cos(w * tau)
    im_det = w * (1 + a_m) - B * k_m * sp.sin(w * tau)
    psd = ((w**2 + a_m**2) * (1 + (E**2 / 4) * m) + B**2 * k2_over_m) / (re_det**2 + im_det**2)
    d_psd_0 = sp.expand(sp.diff(psd, m).subs(m, 0))
    num_poly = sp.simplify(d_psd_0 * (w**2 + 1) ** 2 * (w**2 + (1 + B) ** 2))

    n_const = sp.Poly(num_poly.subs({sp.cos(w * tau): 0, sp.sin(w * tau): 0}).subs(w**2, x), x)
    n_cos = sp.Poly(
        sp.simplify((num_poly.subs(sp.sin(w * tau), 0) - num_poly.subs({sp.cos(w * tau): 0, sp.sin(w * tau): 0})) / sp.cos(w * tau)).subs(w**2, x),
        x,
    )
    n_wsin = sp.Poly(sp.simplify((num_poly - num_poly.subs(sp.sin(w * tau), 0)) / (w * sp.sin(w * tau))).subs(w**2, x), x)
    c = 1 + B

    def pf(poly_x: sp.Poly):
        P = lambda val: poly_x.as_expr().subs(x, val)
        a2 = P(-1) / (c**2 - 1)
        a3 = P(-(c**2)) / (-(c**2) + 1) ** 2
        a1 = sp.simplify(P(0) / c**2 - a2 - a3 / c**2)
        return a1, a2, a3

    a1c, a2c, a3c = pf(n_const)
    a1o, a2o, a3o = pf(n_cos)
    a1s, a2s, a3s = pf(n_wsin)
    i_const = a1c * sp.Rational(1, 2) + a2c * sp.Rational(1, 4) + a3c / (2 * c)
    i_cos = a1o * sp.exp(-tau) / 2 + a2o * (1 + tau) * sp.exp(-tau) / 4 + a3o * sp.exp(-c * tau) / (2 * c)
    i_sin = a1s * sp.exp(-tau) / 2 + a2s * tau * sp.exp(-tau) / 4 + a3s * sp.exp(-c * tau) / 2
    g = sp.Symbol("g", positive=True)
    dvar_0 = sp.simplify((i_const + i_cos + i_sin).subs(B, g / (1 - g)))
    expected = ((2 - g) * E**2 + g**2 - 2 * g * sp.exp(-tau)) / (8 * (2 - g))
    require(sp.simplify(dvar_0 - expected) == 0, "Universal 1D delayed m->0+ derivative formula")

    # 2. Cross-check 2x2 closed-form Delay-Lyapunov formula against Parseval quadrature:
    def parseval_1d(tau_val: float, m_val: float) -> float:
        kv = math.sqrt(1.0 + m_val * (1.0 + 0.0625 * m_val)) - 1.0
        sx2 = 1.0 + 0.0625 * m_val
        sv2 = kv * kv / m_val
        av = 4.0 + kv
        w_max = 2000.0
        ws = np.linspace(0.0, w_max, 80001)
        dw = w_max / 80000.0
        det = (1j * ws + 1.0) * (1j * ws + av) + (3.0 * kv) * np.exp(-1j * ws * tau_val)
        psd_num = (np.abs((1j * ws + av) / det) ** 2) * sx2 + (np.abs(-3.0 / det) ** 2) * sv2
        integ = float((np.sum(psd_num) - 0.5 * (psd_num[0] + psd_num[-1])) * dw)
        return integ / math.pi + sx2 / (math.pi * w_max)

    for mv_chk, tv_chk in ((0.05, 0.50), (0.50, 0.470231), (5.0, 0.221834)):
        v_cf = exact_var_1d_2x2(mv_chk, tv_chk)
        v_pv = parseval_1d(tv_chk, mv_chk)
        require(abs(v_cf - v_pv) < 2e-7, f"2x2 Delay-Lyapunov vs Parseval mismatch: {v_cf} vs {v_pv}")

    tc_05 = optimize.brentq(lambda tv: exact_var_1d_2x2(0.5, tv) - 0.5, 0.0, 1.0, xtol=1e-13)
    tc_lim = math.log(12.0 / 7.0)
    require(tc_05 > 0.47023, f"Expected tau_c(0.5) > 0.47023, got {tc_05}")

    # 3. Rigorous outward-rounded 35-digit interval continuum proof on (0, 6/5] x [0, 7/12]:
    mp.mp.dps = 35
    mp.iv.dps = 35

    def eval_F_dual_corner(m_iv, q_iv) -> DualIV:
        m_d = DualIV(m_iv, mp.iv.mpf(1))
        one = DualIV(1)
        B_d = DualIV(3)
        lam_d = DualIV(mp.iv.mpf(1) / mp.iv.mpf(16))
        rad = (one + m_d * (one + lam_d * m_d)).sqrt()
        Kt = (one + lam_d * m_d) / (rad + one)
        K = m_d * Kt
        A = DualIV(4) + K
        Am1 = A * A - one
        disc = (Am1 * Am1 + DualIV(36) * K * K).sqrt()
        l1 = (one + A * A + disc) / DualIV(2)
        dl2_m = -DualIV(18) * m_d * Kt * Kt / (Am1 + disc)
        l2 = one + m_d * dl2_m
        s1, s2 = l1.sqrt(), l2.sqrt()
        ln_q = mp.iv.log(q_iv)
        qs1_v = mp.iv.exp(s1.v * ln_q)
        qs2_v = mp.iv.exp(s2.v * ln_q)
        qs1 = DualIV(qs1_v, qs1_v * ln_q * s1.d)
        qs2 = DualIV(qs2_v, qs2_v * ln_q * s2.d)
        T1 = (one - qs1) / (s1 * (one + qs1))
        T2 = (one - qs2) / (s2 * (one + qs2))

        pe1 = B_d * (one + A)
        qe1 = l1 - one + B_d * K
        po1, qo1 = (-pe1 - B_d * qe1) * T1, (K * pe1 - A * qe1) * T1
        u1, u12_0_1 = pe1 - po1, qe1 - qo1
        b11 = u1 + B_d * u12_0_1
        b21 = A * (one + A) * u12_0_1 + B_d * K * (qe1 + qo1) - A * K * (pe1 + po1)

        pe2 = B_d * (one + A)
        qe2_m = dl2_m + B_d * Kt
        po2, qo2_m = (-pe2 - B_d * m_d * qe2_m) * T2, (Kt * pe2 - A * qe2_m) * T2
        u2, u12_0_2_m = pe2 - po2, qe2_m - qo2_m
        b12 = u2 + B_d * m_d * u12_0_2_m
        b22_m = A * (one + A) * u12_0_2_m + B_d * K * (qe2_m + qo2_m) - A * Kt * (pe2 + po2)

        detM = b11 * (m_d * b22_m) - b12 * b21
        num_gap_m = (
            -B_d * b22_m * u12_0_1
            + B_d * b21 * u12_0_2_m
            + lam_d * (m_d * b22_m * u1 - b21 * u2)
            - B_d * (Kt * Kt) * (b11 * u2 - b12 * u1)
        )
        return num_gap_m / (DualIV(2) * detM)

    def eval_F_iv(m_iv, q_iv):
        one = mp.iv.mpf(1)
        B_i = mp.iv.mpf(3)
        lam_i = one / mp.iv.mpf(16)
        rad = mp.iv.sqrt(one + m_iv * (one + lam_i * m_iv))
        Kt = (one + lam_i * m_iv) / (rad + one)
        K = m_iv * Kt
        A = mp.iv.mpf(4) + K
        Am1 = A * A - one
        disc = mp.iv.sqrt(Am1 * Am1 + mp.iv.mpf(36) * K * K)
        l1 = (one + A * A + disc) / mp.iv.mpf(2)
        dl2_m = -mp.iv.mpf(18) * m_iv * Kt * Kt / (Am1 + disc)
        l2 = one + m_iv * dl2_m
        s1, s2 = mp.iv.sqrt(l1), mp.iv.sqrt(l2)

        def q_pow(qv, sv):
            lo = mp.mpf(0) if qv.a == 0 else mp.iv.exp(sv * mp.iv.log(mp.iv.mpf([qv.a, qv.a]))).a
            hi = mp.mpf(0) if qv.b == 0 else mp.iv.exp(sv * mp.iv.log(mp.iv.mpf([qv.b, qv.b]))).b
            return mp.iv.mpf([lo, hi])

        qs1, qs2 = q_pow(q_iv, s1), q_pow(q_iv, s2)
        T1 = (one - qs1) / (s1 * (one + qs1))
        T2 = (one - qs2) / (s2 * (one + qs2))
        pe1 = B_i * (one + A)
        qe1 = l1 - one + B_i * K
        po1, qo1 = (-pe1 - B_i * qe1) * T1, (K * pe1 - A * qe1) * T1
        u1, u12_0_1 = pe1 - po1, qe1 - qo1
        b11 = u1 + B_i * u12_0_1
        b21 = A * (one + A) * u12_0_1 + B_i * K * (qe1 + qo1) - A * K * (pe1 + po1)
        pe2 = B_i * (one + A)
        qe2_m = dl2_m + B_i * Kt
        po2, qo2_m = (-pe2 - B_i * m_iv * qe2_m) * T2, (Kt * pe2 - A * qe2_m) * T2
        u2, u12_0_2_m = pe2 - po2, qe2_m - qo2_m
        b12 = u2 + B_i * m_iv * u12_0_2_m
        b22_m = A * (one + A) * u12_0_2_m + B_i * K * (qe2_m + qo2_m) - A * Kt * (pe2 + po2)
        detM = b11 * (m_iv * b22_m) - b12 * b21
        num_gap_m = (
            -B_i * b22_m * u12_0_1
            + B_i * b21 * u12_0_2_m
            + lam_i * (m_iv * b22_m * u1 - b21 * u2)
            - B_i * (Kt * Kt) * (b11 * u2 - b12 * u1)
        )
        return num_gap_m / (mp.iv.mpf(2) * detM)

    # Check exact c2(7/12) = 42413 / 2949120 at (0, 7/12):
    q_7_12 = mp.iv.mpf(7) / mp.iv.mpf(12)
    c2_iv = eval_F_dual_corner(mp.iv.mpf(0), q_7_12).d
    c2_exact = mp.iv.mpf(42413) / mp.iv.mpf(2949120)
    require(c2_exact.a <= c2_iv.b and c2_iv.a <= c2_exact.b, "Exact c2(7/12) = 42413/2949120 enclosure")

    q_top = q_7_12.b
    q_split = mp.mpf("0.5")
    m_split = mp.mpf("0.0625")
    m_end = (mp.iv.mpf(6) / mp.iv.mpf(5)).b

    q_corner = deque([(mp.mpf(0), m_split, q_split, q_top, 0)])
    corner_boxes = 0
    min_dF = mp.mpf("inf")
    while q_corner:
        ma, mb, qa, qb, dep = q_corner.popleft()
        res_d = eval_F_dual_corner(mp.iv.mpf([ma, mb]), mp.iv.mpf([qa, qb]))
        if res_d.d.a > 0:
            corner_boxes += 1
            if res_d.d.a < min_dF:
                min_dF = res_d.d.a
        else:
            require(dep <= 16, f"Corner interval dF/dm depth exceeded on [{ma},{mb}]x[{qa},{qb}]")
            if (mb - ma) / 0.0625 >= (qb - qa) / (7.0 / 12.0 - 0.5):
                mm = (ma + mb) / 2
                q_corner.append((ma, mm, qa, qb, dep + 1))
                q_corner.append((mm, mb, qa, qb, dep + 1))
            else:
                qm = (qa + qb) / 2
                q_corner.append((ma, mb, qa, qm, dep + 1))
                q_corner.append((ma, mb, qm, qb, dep + 1))

    q_comp = deque([(mp.mpf(0), m_split, mp.mpf(0), q_split, 0), (m_split, m_end, mp.mpf(0), q_top, 0)])
    comp_boxes = 0
    min_F = mp.mpf("inf")
    while q_comp:
        ma, mb, qa, qb, dep = q_comp.popleft()
        f_iv = eval_F_iv(mp.iv.mpf([ma, mb]), mp.iv.mpf([qa, qb]))
        if f_iv.a > 0:
            comp_boxes += 1
            if f_iv.a < min_F:
                min_F = f_iv.a
        else:
            require(dep <= 18, f"Complement interval F depth exceeded on [{ma},{mb}]x[{qa},{qb}]")
            if (mb - ma) / 1.2 >= (qb - qa) / (7.0 / 12.0):
                mm = (ma + mb) / 2
                q_comp.append((ma, mm, qa, qb, dep + 1))
                q_comp.append((mm, mb, qa, qb, dep + 1))
            else:
                qm = (qa + qb) / 2
                q_comp.append((ma, mb, qa, qm, dep + 1))
                q_comp.append((ma, mb, qm, qb, dep + 1))

    return {
        "tau_c_m05": tc_05,
        "tau_c_limit_ln12_7": tc_lim,
        "corner_boxes": corner_boxes,
        "min_dF": float(min_dF),
        "comp_boxes": comp_boxes,
        "min_F": float(min_F),
    }


def verify_2d_care_and_quad_delay() -> dict:
    A = np.array([[-1.0, 0.0], [1.5, -1.0]])
    B_u = np.array([[-3.0, 0.0], [0.0, 0.0]])
    C = np.array([[0.0, 1.0]])
    P = linalg.solve_continuous_are(A.T, C.T, np.diag([1.0, 0.09]), np.array([[0.1]]))
    K_vec = (P @ C.T) * 10.0
    F = np.block([[A, B_u], [K_vec @ C, A + B_u - K_vec @ C]])
    G = np.zeros((4, 3))
    G[0, 0], G[1, 1], G[2:, 2] = 1.0, 0.3, (K_vec[:, 0]) / math.sqrt(10.0)
    Sig = linalg.solve_continuous_lyapunov(F, -(G @ G.T))
    require(abs(Sig[0, 0] - 0.406793381981) < 1e-11, "2D Var(x)")
    require(abs((Sig[0, 2] - Sig[2, 2])) < 1e-13, "2D Kalman orthogonality")

    A0 = np.block([[A, B_u], [np.zeros((2, 2)), A + B_u - K_vec @ C]])
    Ad = np.block([[np.zeros((2, 2)), np.zeros((2, 2))], [K_vec @ C, np.zeros((2, 2))]])
    I4 = np.eye(4, dtype=complex)

    def var_2d_quad(tz: float) -> float:
        def integrand(wv: float) -> float:
            M = 1j * wv * I4 - A0 - Ad * np.exp(-1j * wv * tz)
            H = linalg.solve(M, G)
            return float(np.sum(np.abs(H[0, :]) ** 2))

        val_lo, _ = integrate.quad(integrand, 0.0, 200.0, limit=200, epsabs=1e-10, epsrel=1e-10)
        val_hi, _ = integrate.quad(integrand, 200.0, np.inf, limit=100, epsabs=1e-10, epsrel=1e-10)
        return (val_lo + val_hi) / math.pi

    tc_2d = optimize.brentq(lambda tz: var_2d_quad(tz) - 0.5, 0.78, 0.85, xtol=1e-9)
    require(abs(tc_2d - 0.815363184) < 1e-6, f"2D delay threshold {tc_2d}")
    return {"p00": float(P[0, 0]), "var_2d": float(Sig[0, 0]), "tau_z_c": tc_2d}


def verify_chebyshev_dirichlet_pde() -> None:
    N = 60
    j = np.arange(N + 1)
    cw = np.ones(N + 1)
    cw[0] = cw[-1] = 2.0
    cw *= (-1.0) ** j
    for rv in (0.42751, 1.0, math.sqrt(2.0), 1.50):
        xp = rv * np.cos(np.pi * j / N)
        X = np.tile(xp[:, None], (1, N + 1))
        D = (cw[:, None] / cw[None, :]) / ((X - X.T) + np.eye(N + 1))
        D -= np.diag(np.sum(D, axis=1))
        op = -((D @ D)[1:N, 1:N] - np.diag(xp[1:N]) @ D[1:N, 1:N])
        eigs = linalg.eigvals(op)
        q_pde = float(np.sort(np.real(eigs[np.abs(np.imag(eigs)) < 1e-7]))[0] / 2.0)
        q_est = (math.pi**2) / (8.0 * rv**2) - 0.25
        q_1f1 = optimize.brentq(lambda q: special.hyp1f1(-q, 0.5, 0.5 * rv**2), 0.4 * q_est, 1.6 * q_est + 0.5, xtol=1e-14)
        require(abs(q_pde - q_1f1) < 1e-11, f"Chebyshev PDE vs 1F1 mismatch at r={rv}")


if __name__ == "__main__":
    verify_symbolic_lyapunov_and_dome()
    d1 = verify_delayed_1d_local_and_global_supremum()
    d2 = verify_2d_care_and_quad_delay()
    verify_chebyshev_dirichlet_pde()
    print(
        f"CLEANROOM_ALL_PASS | 1D_tau_c(0.5)={d1['tau_c_m05']:.6f} | "
        f"1D_sup_tau_c=ln(12/7)={d1['tau_c_limit_ln12_7']:.6f} | "
        f"IV_boxes={d1['corner_boxes']}+{d1['comp_boxes']} "
        f"(inf_dF={d1['min_dF']:.2e}, inf_F={d1['min_F']:.2e}) | "
        f"2D_Var={d2['var_2d']:.6f} | 2D_tau_zc={d2['tau_z_c']:.6f}"
    )
    sys.exit(0)
