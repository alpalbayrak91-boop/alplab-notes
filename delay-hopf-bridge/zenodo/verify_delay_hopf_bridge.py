#!/usr/bin/env python3
"""
Reproducible Verification Suite:
Delay-Induced Variance Crossover in Delayed Kalman-Bucy Control vs.
Topology-Dependent Over-Filtering Hopf Cutoffs in 2D Sequestration Oscillators (v1.0.0).

Verifies (corresponding to README.md Sections 1-3):
1. Section 1 — Exact 2D delayed Kalman-Bucy / LQG characteristic equation, unconditional
   stability boundary (K_crit, m_crit), high-gain Hopf bound (tau_Hopf_inf), closed-form
   tau=0 Lyapunov variance, Parseval stationary variance, finite-m crossover tau_perf(m),
   and small-m limit tau_0 = ln(12/7) with m=5 and m=100 counterexamples.
2. Section 2 — General dimensionless (kappa = b*k/alpha, El) reduction: small-m limit
   tau_0(kappa, El), tau=0 usefulness equivalence (El^2 < kappa/(1+kappa) <=> tau_0 > 0),
   symbolic proof of the m_tilde -> 0+ asymptotic quadratic-coefficient bound
   V_2 > V_{2,lower}(kappa, u_El) > 0, quadrature-free 2D Kuchler-Mensch stationary
   variance solver (closed_form_2d_J0_J2), small-kappa O(kappa^3) asymptotic expansion
   at El=0, and complete symbolic proof of the 1D (kappa -> +inf) Kuchler-Mensch global
   variance crossover bound across all stable K > 0 and all tau > 0 (SymPy + edge checks).
3. Section 3 — Rank-1 sequestration-coupled biochemical oscillators:
   (a) 1D M=24 ring oscillator: Matrix Determinant Lemma Nyquist Hopf threshold,
       first-order filter U-minimum, over-filtering cutoff, and RK4 growth checks.
   (b) 2D M=196 (7x7x4) chiral sequestration lattice across rho in {2.0, 3.0, 4.0, 5.0}:
       topology-derived coherence ceiling R1_max_2D(rho) vs. cot(pi/28)=8.875245, base Hopf,
       filter U-minimum, and 197x197 augmented-Jacobian over-filtering cutoff tau_f_cutoff(rho).

Scope & Limitations:
- Global non-crossing V(m_tilde, tau_0) >= V_0 for general finite (kappa, m_tilde) across the
  entire 2D stable region remains a sweep-supported conjecture (not a closed global proof).
- This verification script does not reproduce the high-N stochastic tau-leaping runs
  (which are only summarized in README.md Section 4); all runtime checks remain active
  under both `python3` and `python3 -O` (zero bare `assert` statements).
"""
from decimal import Decimal, localcontext
from fractions import Fraction
import json
import math
import random
import time
import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar, root


def _check(cond: bool, msg: str) -> None:
    """Fail-closed runtime verification gate active under both normal and `-O` execution."""
    if not cond:
        raise RuntimeError(f"Verification check failed: {msg}")


# ---------------------------------------------------------------------------
# Section 1: Delayed 2D Kalman-Bucy / LQG Exact DDE and Parseval Crossover
# ---------------------------------------------------------------------------
def kb_params(m, k=3.0, El=0.50, a=1.0, b=1.0, sw=1.0, sv=1.0):
    V0 = sw * sw / (2.0 * a)
    lam = (El * V0 / sv) ** 2
    if m > 0:
        x = m * (sw * sw + lam * m) / (sv * sv)
        K = x / (math.sqrt(a * a + x) + a)
    else:
        K = 0.0
    P = (sv * sv / m) * K if m > 0 else V0
    return V0, lam, P, K


def kb_hopf_inf(k=3.0, a=1.0, b=1.0):
    bk = b * k
    if bk <= a:
        return None, None
    w = math.sqrt(bk * bk - a * a)
    tau = (math.pi - math.acos(a / bk)) / w
    return tau, w


def kb_hopf_2d(m, k=3.0, El=0.50, a=1.0, b=1.0, sw=1.0, sv=1.0):
    _, _, _, K = kb_params(m, k, El, a, b, sw, sv)
    c1 = a
    c2 = a + b * k + K
    gain = b * k * K
    L0 = gain / (c1 * c2)
    if L0 <= 1.0:
        return None, None, K, L0
    u = 2.0 * (gain * gain - c1 * c1 * c2 * c2) / (
        (c1 * c1 + c2 * c2) + math.sqrt((c1 * c1 - c2 * c2) ** 2 + 4.0 * gain * gain)
    )
    w = math.sqrt(u)
    tau = (math.pi - math.atan(w / c1) - math.atan(w / c2)) / w
    return tau, w, K, L0


def kb_V_tau0_closed(m, k=3.0, El=0.50, a=1.0, b=1.0, sw=1.0, sv=1.0):
    V0, lam, _, K = kb_params(m, k, El, a, b, sw, sv)
    if m <= 0.0:
        return V0
    c1 = a
    c2 = a + b * k + K
    gain = b * k * K
    Sx = sw * sw + lam * m
    Sy = (sv * sv) / m
    tr = c1 + c2
    det = c1 * c2 + gain
    return float(((c2 * c2 + det) * Sx + gain * gain * Sy) / (2.0 * tr * det))


def kb_parseval_V(m, tau, k=3.0, El=0.50, a=1.0, b=1.0, sw=1.0, sv=1.0):
    V0, lam, _, K = kb_params(m, k, El, a, b, sw, sv)
    if m <= 0.0:
        return V0
    v0_m = kb_V_tau0_closed(m, k, El, a, b, sw, sv)
    if tau == 0.0:
        return v0_m
    c1 = a
    c2 = a + b * k + K
    gain = b * k * K
    Sx = sw * sw + lam * m
    Sy = (sv * sv) / m

    def diff_integrand(w):
        iw = 1j * w
        D0 = (iw + c1) * (iw + c2) + gain
        Dt = (iw + c1) * (iw + c2) + gain * np.exp(-iw * tau)
        ad0 = D0.real * D0.real + D0.imag * D0.imag
        adt = Dt.real * Dt.real + Dt.imag * Dt.imag
        num = (c2 * c2 + w * w) * Sx + gain * gain * Sy
        return (num * (1.0 / adt - 1.0 / ad0)) / math.pi

    val, _ = quad(diff_integrand, 0.0, 400.0, limit=500, epsabs=1e-13, epsrel=1e-11)
    return float(v0_m + val)


def kb_exact_audit():
    a, b, k, El, sw, sv = 1.0, 1.0, 3.0, 0.50, 1.0, 1.0
    V0 = sw * sw / (2.0 * a)
    lam = (El * V0 / sv) ** 2
    tau_inf, w_inf = kb_hopf_inf(k, a, b)
    K_crit = a * (a + b * k) / (b * k - a)
    rhs = (K_crit + a) ** 2 - a * a
    m_crit = (-1.0 + math.sqrt(1.0 + 4.0 * lam * rhs)) / (2.0 * lam)

    c0 = sw * sw / (2.0 * a * sv * sv)
    c20 = a + b * k
    term1 = lam / (2.0 * a)
    term2 = ((b * k * c0) ** 2) * (sv * sv) / (2.0 * a * c20 * (a + c20))
    coeff3 = 2.0 * (sw * sw) * b * k * c0 / (((2.0 * a) ** 2) * (a + c20))
    tau_0_limit = -math.log((term1 + term2) / coeff3) / a

    m_useful = brentq(lambda m: kb_V_tau0_closed(m, k, El, a, b, sw, sv) - V0, 1.0, 50.0, xtol=1e-12)

    small_m_limit_check = []
    for m in [1e-4, 1e-3, 1e-2, 0.1]:
        tp = brentq(lambda t: kb_parseval_V(m, t, k, El, a, b, sw, sv) - V0, 0.0, 0.60, xtol=1e-12)
        small_m_limit_check.append({
            "m": m,
            "tau_perf": round(tp, 10),
            "tau_perf_minus_tau0": round(tp - tau_0_limit, 10),
            "slope_per_m": round((tp - tau_0_limit) / m, 6),
            "V_at_tau0": round(kb_parseval_V(m, tau_0_limit, k, El, a, b, sw, sv), 10),
        })

    m_table = []
    for m in [0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 100.0]:
        th, wh, K, L0 = kb_hopf_2d(m, k, El, a, b, sw, sv)
        v0_val = kb_V_tau0_closed(m, k, El, a, b, sw, sv)
        v40 = kb_parseval_V(m, 0.40, k, El, a, b, sw, sv)
        v60 = kb_parseval_V(m, 0.60, k, El, a, b, sw, sv)
        v_tau0 = kb_parseval_V(m, tau_0_limit, k, El, a, b, sw, sv)
        tau_perf = None
        if v0_val < V0:
            hi_t = 0.65 if th is None else min(0.65, th * 0.95)
            if kb_parseval_V(m, hi_t, k, El, a, b, sw, sv) > V0:
                tau_perf = brentq(lambda t: kb_parseval_V(m, t, k, El, a, b, sw, sv) - V0, 0.0, hi_t, xtol=1e-9)
        m_table.append({
            "m": m,
            "K": round(K, 6),
            "L0": round(L0, 6),
            "tau_perf": round(tau_perf, 6) if tau_perf is not None else None,
            "tau_hopf_2d": round(th, 6) if th is not None else None,
            "V_tau0": round(v0_val, 6),
            "V_tau040": round(v40, 6),
            "V_tau060": round(v60, 6),
            "V_at_tau0_limit": round(v_tau0, 6),
        })

    return {
        "tau_hopf_inf_k3": round(tau_inf, 6),
        "w_hopf_inf_k3": round(w_inf, 6),
        "K_crit": round(K_crit, 6),
        "m_crit": round(m_crit, 6),
        "m_useful_V_tau0_eq_V0": round(m_useful, 8),
        "tau_0_small_m_limit": round(tau_0_limit, 8),
        "tau_0_exact_formula": "lim_{m->0+} tau_perf(m) = ln(12/7)",
        "small_m_limit_check": small_m_limit_check,
        "m_table": m_table,
    }


# ---------------------------------------------------------------------------
# Section 2: Dimensionless (kappa, El) Reduction, Quadrature-Free 2D
# Kuchler-Mensch Solver, and Symbolic 1D / Asymptotic Theorems
# ---------------------------------------------------------------------------
def kb_dimless_tau0(kappa: float, El: float) -> float:
    return math.log((2.0 * kappa * (1.0 + kappa)) / (El * El * (1.0 + kappa) * (2.0 + kappa) + kappa * kappa))


def kb_dimless_m_useful(kappa: float, El: float):
    if El * El >= kappa / (1.0 + kappa):
        return 0.0
    if El == 0.0:
        return float("inf")
    S = 2.0 * (kappa - (kappa + 1.0) * El * El) / (El * El)
    A = 1.0 - El * El
    B = -2.0 * (S + 2.0)
    C = S * (S + 2.0)
    return float((-B - math.sqrt(B * B - 4.0 * A * C)) / (2.0 * A))


def kb_dimless_V2_closed(kappa: float, El: float, tau_tilde: float) -> float:
    c = 1.0 + kappa
    K2 = 0.5 * (El * El - 1.0)
    et = math.exp(-tau_tilde)
    I1 = -kappa * et / (c + 1.0)
    I_Sy1 = 0.5 * kappa * kappa / (c * (c + 1.0))
    A1 = 0.5 * El * El * I1
    A2 = K2 * I1
    A3 = kappa * et / ((c + 1.0) ** 2)
    B1 = 0.5 * kappa * kappa * (et * et) / ((c + 1.0) ** 2)
    B2 = kappa * kappa * (c + 2.0) / (2.0 * c * (c + 1.0) ** 2)
    C1 = 2.0 * K2 * I_Sy1
    C2 = -kappa * kappa * (2.0 * c + 1.0) / (2.0 * c * c * (c + 1.0) ** 2)
    C3 = -(kappa ** 3) * (et - math.exp(-c * tau_tilde) / (c * c)) / (2.0 * (c * c - 1.0) * (c + 1.0))
    return float(A1 + A2 + A3 + B1 + B2 + C1 + C2 + C3)


def kb_dimless_V2_lower_threshold(kappa: float) -> float:
    """Exact critical-boundary limit lim_{u_El -> +inf} V_{2,lower}(kappa, u_El) at El^2 = kappa/(1+kappa)."""
    if kappa <= 0.0:
        raise ValueError("kb_dimless_V2_lower_threshold requires kappa > 0")
    num_norm = kappa * (kappa * kappa + 3.0 * kappa + 4.0)
    den_norm = 2.0 * ((1.0 + kappa) ** 4) * ((2.0 + kappa) ** 2)
    return float(num_norm / den_norm)


kb_dimless_V2_lower_at_threshold = kb_dimless_V2_lower_threshold


def kb_dimless_V2_lower(kappa: float, El: float) -> float:
    """Strict useful-branch rational lower bound V_{2,lower}(kappa, u_El) for El^2 <= kappa/(1+kappa).

    Enforces a tolerance-free fail-closed IEEE-754 domain contract: raises ValueError
    whenever El * El > kappa / (1.0 + kappa) (including float64 sqrt(emax2) values that
    round +1 ULP above emax2, such as kappa=1 or kappa=10; query exact threshold values
    via kb_dimless_V2_lower_threshold(kappa)).
    """
    if kappa <= 0.0 or El < 0.0:
        raise ValueError("kb_dimless_V2_lower requires kappa > 0 and El >= 0")
    emax2 = kappa / (1.0 + kappa)
    y = El * El
    if y > emax2:
        raise ValueError("kb_dimless_V2_lower is defined only on El^2 <= kappa/(1+kappa); use kb_dimless_V2_lower_threshold(kappa) for the exact threshold")
    if y == emax2:
        return kb_dimless_V2_lower_threshold(kappa)
    if emax2 - y < 1e-12 * (1.0 + emax2):
        with localcontext() as ctx:
            ctx.prec = 84
            kf = Decimal.from_float(float(kappa))
            ef = Decimal.from_float(float(El))
            emax2_d = kf / (Decimal(1) + kf)
            y_d = ef * ef
            if y_d > emax2_d:
                raise ValueError("Exact IEEE-754 El^2 exceeds kappa/(1+kappa)")
            if y_d == emax2_d:
                return kb_dimless_V2_lower_threshold(kappa)
            u_d = y_d / (emax2_d - y_d)
            num_d = kf * (
                (kf ** 3) * (Decimal(1) + Decimal(4) * u_d)
                + Decimal(4) * (kf ** 2) * (Decimal(1) + Decimal(5) * u_d + u_d * u_d)
                + Decimal(12) * kf * u_d * (Decimal(2) + u_d)
                + Decimal(16) * u_d * (Decimal(1) + u_d)
            )
            den_d = Decimal(8) * ((Decimal(1) + kf) ** 4) * ((Decimal(2) + kf) ** 2) * ((Decimal(1) + u_d) ** 2)
            return float(num_d / den_d)
    u_el = y / (emax2 - y)
    num = kappa * (
        (kappa ** 3) * (1.0 + 4.0 * u_el)
        + 4.0 * (kappa ** 2) * (1.0 + 5.0 * u_el + u_el * u_el)
        + 12.0 * kappa * u_el * (2.0 + u_el)
        + 16.0 * u_el * (1.0 + u_el)
    )
    den = 8.0 * ((1.0 + kappa) ** 4) * ((2.0 + kappa) ** 2) * ((1.0 + u_el) ** 2)
    return float(num / den)


def kb_dimless_hopf_2d(kappa: float, El: float, m_tilde: float):
    x = 2.0 * m_tilde + El * El * m_tilde * m_tilde
    K = x / (math.sqrt(1.0 + x) + 1.0)
    c1 = 1.0
    c2 = 1.0 + kappa + K
    g = kappa * K
    if g <= c1 * c2:
        return None
    u = 2.0 * (g * g - c1 * c1 * c2 * c2) / (
        (c1 * c1 + c2 * c2) + math.sqrt((c1 * c1 - c2 * c2) ** 2 + 4.0 * g * g)
    )
    w = math.sqrt(u)
    return float((math.pi - math.atan(w / c1) - math.atan(w / c2)) / w)


def closed_form_2d_J0_J2(c1_v: float, c2_v: float, g_v: float, tau_v: float):
    """Exact quadrature-free 2x2 parity-reduced 2D Kuchler-Mensch stationary moments (J0, J2).

    Solves the delayed autocovariance boundary-value system for
    D(s) = (s + c1)(s + c2) + g * exp(-s * tau), remaining C^inf-smooth across
    L0 = g / (c1 * c2) = 1 (lambda_2^2 = 0) and eliminating quadrature truncation.
    Near-degenerate collinear modes (kappa + K << 1) are promoted to 84-digit exact
    IEEE-754 Decimal arithmetic in kb_dimless_V_ratio / kb_dimless_V_excess.
    """
    b_sum = c1_v * c1_v + c2_v * c2_v
    disc = math.hypot((c1_v - c2_v) * (c1_v + c2_v), 2.0 * g_v)
    l1_sq = 0.5 * (b_sum + disc)
    l2_sq = 2.0 * (c1_v * c1_v * c2_v * c2_v - g_v * g_v) / (b_sum + disc)

    h = 0.5 * tau_v
    l1 = math.sqrt(l1_sq)
    e1 = math.exp(-2.0 * l1 * h)
    ch1 = 0.5 * (1.0 + e1)
    sh1 = -0.5 * math.expm1(-2.0 * l1 * h)
    al1 = -(l1_sq + c1_v * c2_v + g_v) / ((c1_v + c2_v) * l1)
    S1, dS1, ddS1 = ch1, l1 * sh1, l1_sq * ch1
    D1, dD1, ddD1 = al1 * sh1, al1 * l1 * ch1, al1 * l1_sq * sh1

    u2 = l2_sq * h * h
    if abs(u2) < 1e-4:
        ch2 = 1.0 + u2 * (0.5 + u2 * (1.0 / 24.0 + u2 * (1.0 / 720.0 + u2 / 40320.0)))
        sh2_over_l2 = h * (1.0 + u2 * (1.0 / 6.0 + u2 * (1.0 / 120.0 + u2 * (1.0 / 5040.0 + u2 / 362880.0))))
    elif l2_sq > 0.0:
        l2 = math.sqrt(l2_sq)
        e2 = math.exp(-2.0 * l2 * h)
        ch2 = 0.5 * (1.0 + e2)
        sh2_over_l2 = -0.5 * math.expm1(-2.0 * l2 * h) / l2
    else:
        w2 = math.sqrt(-l2_sq)
        ch2 = math.cos(w2 * h)
        sh2_over_l2 = math.sin(w2 * h) / w2

    lal2 = -(l2_sq + c1_v * c2_v + g_v) / (c1_v + c2_v)
    S2, dS2, ddS2 = ch2, l2_sq * sh2_over_l2, l2_sq * ch2
    D2, dD2, ddD2 = lal2 * sh2_over_l2, lal2 * ch2, lal2 * l2_sq * sh2_over_l2

    r10, r11 = dD1 - dS1, dD2 - dS2
    r20 = 0.5 * (c1_v + c2_v) * (ddS1 - ddD1) - 0.5 * g_v * (dS1 + dD1)
    r21 = 0.5 * (c1_v + c2_v) * (ddS2 - ddD2) - 0.5 * g_v * (dS2 + dD2)
    det = r10 * r21 - r11 * r20
    A1, A2 = r11 / det, -r10 / det
    J0 = 0.5 * (A1 * (S1 - D1) + A2 * (S2 - D2))
    J2 = -0.5 * (A1 * (ddS1 - ddD1) + A2 * (ddS2 - ddD2))
    return J0, J2


def _decimal_V_excess(
    kappa: float,
    El: float,
    m_tilde: float,
    tau_tilde: float | None = None,
    prec: int = 84,
) -> float:
    """84-digit exact IEEE-754 stdlib Decimal evaluation of V(m_tilde, tau)/V_0 - 1.

    Converts IEEE-754 float64 inputs via Decimal.from_float so near-boundary nextafter
    witnesses suffer zero binary-to-decimal string rounding drift. When tau_tilde is
    None, computes the clipped small-m crossover delay tau_0^+(kappa, El) =
    max(0, tau_0(kappa, El)) directly in 84-digit Decimal so sub-critical boundary
    neighbors where float64 kb_dimless_tau0 collapses to 0.0 do not falsely evaluate
    zero delay.
    """
    with localcontext() as ctx:
        ctx.prec = prec
        kap = Decimal.from_float(float(kappa))
        el = Decimal.from_float(float(El))
        mt = Decimal.from_float(float(m_tilde))
        half = Decimal(1) / Decimal(2)
        if tau_tilde is None:
            num_t = Decimal(2) * kap * (Decimal(1) + kap)
            den_t = el * el * (Decimal(1) + kap) * (Decimal(2) + kap) + kap * kap
            tau = (num_t / den_t).ln() if num_t > den_t else Decimal(0)
        else:
            tau = Decimal.from_float(float(tau_tilde))

        def d_even_series(u_val: Decimal) -> Decimal:
            term = Decimal(1)
            tot = Decimal(1)
            k = 1
            while True:
                term = term * u_val / Decimal((2 * k - 1) * (2 * k))
                if tot + term == tot:
                    break
                tot += term
                k += 1
            return tot

        def d_odd_series(u_val: Decimal) -> Decimal:
            term = Decimal(1)
            tot = Decimal(1)
            k = 1
            while True:
                term = term * u_val / Decimal((2 * k) * (2 * k + 1))
                if tot + term == tot:
                    break
                tot += term
                k += 1
            return tot

        x = Decimal(2) * mt + el * el * mt * mt
        K = x / ((Decimal(1) + x).sqrt() + Decimal(1))
        c1 = Decimal(1)
        dc = kap + K
        c2 = Decimal(1) + dc
        g = kap * K
        Sx = Decimal(1) + half * el * el * mt
        Sy = Decimal(1) / (Decimal(2) * mt)
        if tau <= 0:
            v0 = ((c2 * c2 + c1 * c2 + g) * Sx + g * g * Sy) / ((c1 + c2) * (c1 * c2 + g))
            return float(v0 - Decimal(1))

        diff_c_sq = dc * (Decimal(2) + dc)
        b_sum = c1 * c1 + c2 * c2
        disc = (diff_c_sq * diff_c_sq + Decimal(4) * g * g).sqrt()
        l1_sq = half * (b_sum + disc)
        l2_sq = Decimal(2) * (c1 * c1 * c2 * c2 - g * g) / (b_sum + disc)
        h = half * tau
        l1 = l1_sq.sqrt()
        e1 = (-Decimal(2) * l1 * h).exp()
        ch1, sh1 = half * (Decimal(1) + e1), half * (Decimal(1) - e1)
        al1 = -(l1_sq + c1 * c2 + g) / ((c1 + c2) * l1)
        S1, dS1, ddS1 = ch1, l1 * sh1, l1_sq * ch1
        D1, dD1, ddD1 = al1 * sh1, al1 * l1 * ch1, al1 * l1_sq * sh1

        u2 = l2_sq * h * h
        if abs(u2) <= Decimal(1):
            ch2 = d_even_series(u2)
            sh2_over_l2 = h * d_odd_series(u2)
        elif l2_sq > 0:
            l2 = l2_sq.sqrt()
            e2 = (-Decimal(2) * l2 * h).exp()
            ch2, sh2_over_l2 = half * (Decimal(1) + e2), half * (Decimal(1) - e2) / l2
        else:
            ch2 = d_even_series(u2)
            sh2_over_l2 = h * d_odd_series(u2)

        lal2 = -(l2_sq + c1 * c2 + g) / (c1 + c2)
        S2, dS2, ddS2 = ch2, l2_sq * sh2_over_l2, l2_sq * ch2
        D2, dD2, ddD2 = lal2 * sh2_over_l2, lal2 * ch2, lal2 * l2_sq * sh2_over_l2
        r10, r11 = dD1 - dS1, dD2 - dS2
        r20 = half * (c1 + c2) * (ddS1 - ddD1) - half * g * (dS1 + dD1)
        r21 = half * (c1 + c2) * (ddS2 - ddD2) - half * g * (dS2 + dD2)
        det = r10 * r21 - r11 * r20
        A1, A2 = r11 / det, -r10 / det
        J0 = half * (A1 * (S1 - D1) + A2 * (S2 - D2))
        J2 = -half * (A1 * (ddS1 - ddD1) + A2 * (ddS2 - ddD2))
        return float((c2 * c2 * Sx + g * g * Sy) * J0 + Sx * J2 - Decimal(1))


def _raw_kb_dimless_V_ratio_f64(kappa: float, El: float, m_tilde: float, tau_tilde: float) -> float:
    x = 2.0 * m_tilde + El * El * m_tilde * m_tilde
    K = x / (math.sqrt(1.0 + x) + 1.0)
    c1 = 1.0
    c2 = 1.0 + kappa + K
    g = kappa * K
    Sx = 1.0 + 0.5 * El * El * m_tilde
    Sy = 1.0 / (2.0 * m_tilde)
    if tau_tilde <= 0.0:
        v0 = ((c2 * c2 + c1 * c2 + g) * Sx + g * g * Sy) / ((c1 + c2) * (c1 * c2 + g))
        return float(v0)
    J0, J2 = closed_form_2d_J0_J2(c1, c2, g, tau_tilde)
    return float((c2 * c2 * Sx + g * g * Sy) * J0 + Sx * J2)


def kb_dimless_V_ratio(kappa: float, El: float, m_tilde: float, tau_tilde: float) -> float:
    x = 2.0 * m_tilde + El * El * m_tilde * m_tilde
    K = x / (math.sqrt(1.0 + x) + 1.0)
    raw_v = _raw_kb_dimless_V_ratio_f64(kappa, El, m_tilde, tau_tilde)
    if tau_tilde <= 0.0 or (kappa + K < 0.1) or abs(raw_v - 1.0) < 1e-7:
        return float(1.0 + _decimal_V_excess(kappa, El, m_tilde, tau_tilde))
    return raw_v


def kb_dimless_V_excess(
    kappa: float,
    El: float,
    m_tilde: float,
    tau_tilde: float | None = None,
) -> float:
    """Exact stationary variance excess V(m_tilde, tau)/V_0 - 1.

    When tau_tilde is None (default), evaluates at the clipped small-m crossover
    delay tau_0^+(kappa, El) = max(0, tau_0(kappa, El)). Promotes to 84-digit exact
    IEEE-754 Decimal arithmetic whenever kappa + K < 0.1, |excess| < 1e-7, or
    (tau_tilde is None and tv < 1e-7), eliminating both near-degenerate mode
    cancellation (kappa + K << 1) and near-boundary float64 tau_0 collapse.
    """
    x = 2.0 * m_tilde + El * El * m_tilde * m_tilde
    K = x / (math.sqrt(1.0 + x) + 1.0)
    tv = max(0.0, kb_dimless_tau0(kappa, El)) if tau_tilde is None else tau_tilde
    ex64 = _raw_kb_dimless_V_ratio_f64(kappa, El, m_tilde, tv) - 1.0
    if (kappa + K < 0.1) or abs(ex64) < 1e-7 or (tau_tilde is None and tv < 1e-7):
        return _decimal_V_excess(kappa, El, m_tilde, tau_tilde)
    return ex64


def kuchler_mensch_I(K: float, tau: float) -> float:
    """Exact 1D scalar DDE stationary variance factor I(K, tau) = (2/pi)*int dw/|iw + 1 + K*e^{-iw*tau}|^2."""
    if abs(K - 1.0) < 1e-12:
        return 0.5 * (1.0 + tau)
    if K < 1.0:
        r = math.sqrt(1.0 - K * K)
        return (1.0 + K * math.sinh(r * tau) / r) / (1.0 + K * math.cosh(r * tau))
    omega_k = math.sqrt(K * K - 1.0)
    return (1.0 + K * math.sin(omega_k * tau) / omega_k) / (1.0 + K * math.cos(omega_k * tau))


def kb_1d_kuchler_mensch_audit():
    """Section 2 (1D grid sweep): kappa -> +inf 1D Step 1 (I > I_1, K <= 1) and Step 2 (K(K+1)/m_tilde * I_1 > 1)."""
    min_step1_gap = 1e9
    min_step2_gap = 1e9
    min_1d_excess_all = 1e9
    for El in np.linspace(0.0, 0.99, 40):
        u = 0.5 * (1.0 + El * El)
        t0 = math.log(1.0 / u)
        for m in np.geomspace(1e-4, 1e3, 80):
            x = 2.0 * m + El * El * m * m
            K = x / (math.sqrt(1.0 + x) + 1.0)
            if K > 1.0:
                omega_k = math.sqrt(K * K - 1.0)
                th = (math.pi - math.acos(1.0 / K)) / omega_k
                if t0 >= th:
                    continue
            I_ex = kuchler_mensch_I(K, t0)
            I_1 = (1.0 + K * math.sinh(t0)) / (1.0 + K * math.cosh(t0))
            if K <= 1.0:
                min_step1_gap = min(min_step1_gap, I_ex - I_1)
            step2_val = (K * (K + 1.0) / m) * I_1 - 1.0
            min_step2_gap = min(min_step2_gap, step2_val)
            min_1d_excess_all = min(min_1d_excess_all, (K * (K + 1.0) / m) * I_ex - 1.0)
    return {
        "min_step1_I_minus_I1_K_le_1": min_step1_gap,
        "min_step2_lower_bound_minus_1": min_step2_gap,
        "min_1d_V_ratio_minus_1_all_stable": min_1d_excess_all,
    }


def kb_1d_k_le_1_and_step2_proof_audit():
    """Section 2 (SymPy proof): 1D K in (0, 1] for all tau > 0 and 1D Step 2 for all K > 0, El in [0, 1)."""
    K_s, r_s, tau_s, x_s = sp.symbols("K r tau x", positive=True)
    Delta_hyp = (1 + K_s * sp.sinh(r_s * tau_s) / r_s) * (1 + K_s * sp.cosh(tau_s)) - (
        1 + K_s * sp.sinh(tau_s)
    ) * (1 + K_s * sp.cosh(r_s * tau_s))
    A_hyp = sp.sinh(r_s * tau_s) / r_s - sp.cosh(r_s * tau_s) + sp.exp(-tau_s)
    B_hyp = sp.sinh(r_s * tau_s) / r_s * sp.cosh(tau_s) - sp.cosh(r_s * tau_s) * sp.sinh(tau_s)

    _check(
        sp.simplify((Delta_hyp - K_s * (A_hyp + K_s * B_hyp)).rewrite(sp.exp)) == 0,
        "1D K<=1 hyperbolic decomposition identity failed",
    )
    _check(sp.simplify(A_hyp.subs(tau_s, 0)) == 0, "1D A_hyp(r, 0) == 0 failed")
    dA_target = (
        sp.Rational(1, 2) * (1 - r_s) * sp.exp(r_s * tau_s)
        + sp.Rational(1, 2) * (1 + r_s) * sp.exp(-r_s * tau_s)
        - sp.exp(-tau_s)
    )
    _check(
        sp.simplify((sp.diff(A_hyp, tau_s) - dA_target).rewrite(sp.exp)) == 0,
        "1D dA_hyp/dtau convex-combination identity failed",
    )
    weighted_exp = sp.simplify(
        sp.Rational(1, 2) * (1 - r_s) * (r_s * tau_s)
        + sp.Rational(1, 2) * (1 + r_s) * (-r_s * tau_s)
        + r_s**2 * tau_s
    )
    _check(weighted_exp == 0, "1D Jensen exponent average == -r^2 * tau failed")
    _check(
        sp.simplify(B_hyp - sp.cosh(tau_s) * sp.cosh(r_s * tau_s) * (sp.tanh(r_s * tau_s) / r_s - sp.tanh(tau_s))) == 0,
        "1D B_hyp tanh(r*tau)/r factorization failed",
    )
    dtanh_over_x = sp.simplify(
        (sp.diff(sp.tanh(x_s) / x_s, x_s) - (2 * x_s - sp.sinh(2 * x_s)) / (2 * x_s**2 * sp.cosh(x_s) ** 2)).rewrite(sp.exp)
    )
    _check(dtanh_over_x == 0, "d/dx (tanh(x)/x) negative-slope identity failed")

    N_K1 = (1 + tau_s) * (1 + sp.cosh(tau_s)) - 2 * (1 + sp.sinh(tau_s))
    _check(sp.simplify(N_K1.subs(tau_s, 0)) == 0, "K=1 N(0) == 0 failed")
    _check(sp.simplify(sp.diff(N_K1, tau_s).subs(tau_s, 0)) == 0, "K=1 N'(0) == 0 failed")
    _check(
        sp.simplify(sp.diff(N_K1, tau_s, 2) - (1 + tau_s) * sp.cosh(tau_s)) == 0,
        "K=1 N''(tau) == (1 + tau)*cosh(tau) failed",
    )

    # Bijective rational parameterization of 1D Step 2 for all K > 0 and El^2 in [0, 1):
    # m_tilde = K + K^2 / (2*(1 + p)) with K > 0, p >= 0 <=> El^2 = 4*p*(p+1)/(K + 2*p + 2)^2 in [0, 1).
    p_s = sp.Symbol("p", nonnegative=True)
    m_param = K_s + K_s**2 / (2 * (1 + p_s))
    el2_param = sp.simplify((K_s * (K_s + 2) - 2 * m_param) / m_param**2)
    _check(
        sp.simplify(el2_param - 4 * p_s * (p_s + 1) / (K_s + 2 * p_s + 2) ** 2) == 0,
        "Step 2 bijective El^2 parameterization failed",
    )
    _check(
        sp.simplify((1 - el2_param) - (K_s**2 + 4 * K_s * p_s + 4 * K_s + 4 * p_s + 4) / (K_s + 2 * p_s + 2) ** 2) == 0,
        "Step 2 1 - El^2 > 0 identity failed",
    )
    u_param = sp.Rational(1, 2) * (1 + el2_param)
    I1_param = (2 * u_param + K_s * (1 - u_param**2)) / (2 * u_param + K_s * (1 + u_param**2))
    step2_rat = sp.factor(sp.together((K_s * (K_s + 1) / m_param) * I1_param - 1))
    num_s2, den_s2 = sp.fraction(step2_rat)
    poly_num = sp.Poly(sp.expand(num_s2), K_s, p_s)
    poly_den = sp.Poly(sp.expand(den_s2), K_s, p_s)
    if poly_den.coeffs()[0] < 0:
        poly_num = sp.Poly(-sp.expand(num_s2), K_s, p_s)
        poly_den = sp.Poly(-sp.expand(den_s2), K_s, p_s)
    num_coeffs = [int(c) for c in poly_num.coeffs()]
    den_coeffs = [int(c) for c in poly_den.coeffs()]
    _check(len(num_coeffs) == 19 and all(c > 0 for c in num_coeffs), "Step 2 numerator coefficients must all be > 0")
    _check(len(den_coeffs) >= 20 and all(c > 0 for c in den_coeffs), "Step 2 denominator coefficients must all be > 0")
    step2_at_el0 = sp.simplify(step2_rat.subs(p_s, 0) - K_s**2 / ((K_s + 2) * (5 * K_s + 4)))
    _check(step2_at_el0 == 0, "Step 2 boundary p=0 (El=0) rational reduction failed")

    return {
        "k_le_1_all_tau_positive_verified": True,
        "step2_all_k_positive_verified": True,
        "step2_positive_numerator_terms": len(num_coeffs),
        "step2_positive_denominator_terms": len(den_coeffs),
    }


def kb_1d_k_gt_1_step1_proof_audit():
    """Section 2 (SymPy + edge audit): 1D (kappa -> +inf) stable K > 1 branch I(K, tau) > I_1(K, tau)."""
    K, omega_k, tau, vartheta, phi = sp.symbols("K omega_k tau vartheta phi", positive=True)
    Delta = (1 + K * sp.sin(omega_k * tau) / omega_k) * (1 + K * sp.cosh(tau)) - (
        1 + K * sp.sinh(tau)
    ) * (1 + K * sp.cos(omega_k * tau))
    A = sp.sin(omega_k * tau) / omega_k - sp.cos(omega_k * tau) + sp.exp(-tau)
    B = sp.sin(omega_k * tau) / omega_k * sp.cosh(tau) - sp.cos(omega_k * tau) * sp.sinh(tau)

    _check(sp.simplify((Delta - K * (A + K * B)).rewrite(sp.exp)) == 0, "K>1 Delta decomposition failed")
    _check(sp.simplify(A.subs(tau, 0)) == 0, "K>1 A(omega_k, 0) == 0 failed")
    _check(
        sp.simplify(sp.diff(A, tau) - (omega_k * sp.sin(omega_k * tau) + sp.cos(omega_k * tau) - sp.exp(-tau))) == 0,
        "K>1 dA/dtau identity failed",
    )

    quad_expr = sp.expand((omega_k + vartheta) * (sp.cos(vartheta) + omega_k * sp.sin(vartheta)) - omega_k)
    c1_coeff = sp.collect(quad_expr, omega_k, evaluate=False)[omega_k]
    _check(
        sp.simplify(quad_expr - (sp.sin(vartheta) * omega_k**2 + c1_coeff * omega_k + vartheta * sp.cos(vartheta))) == 0,
        "K>1 quadratic expansion in omega_k failed",
    )
    _check(
        sp.simplify(sp.trigsimp(c1_coeff.subs(vartheta, 2 * phi) - 2 * sp.sin(phi) * sp.cos(phi) * (2 * phi - sp.tan(phi)))) == 0,
        "K>1 c1(2*phi) trigonometric factorization failed",
    )
    _check(
        sp.simplify((sp.cos(vartheta) + omega_k * sp.sin(vartheta) - 1 / (1 + vartheta / omega_k)) - quad_expr / (omega_k + vartheta)) == 0,
        "K>1 rational lower bound on dA/dtau failed",
    )
    _check(
        sp.simplify(B - sp.cosh(tau) * sp.cos(omega_k * tau) * (sp.tan(omega_k * tau) / omega_k - sp.tanh(tau))) == 0,
        "K>1 B factorization failed",
    )
    _check(sp.simplify(sp.diff(sp.tan(vartheta) - vartheta, vartheta) - sp.tan(vartheta) ** 2) == 0, "d/dvartheta(tan-vartheta) failed")
    _check(sp.simplify(sp.diff(tau - sp.tanh(tau), tau) - sp.tanh(tau) ** 2) == 0, "d/dtau(tau-tanh) failed")

    min_delta = 1e9
    min_gap = 1e9
    pts_checked = 0
    for Kv in [1.0 + 1e-6, 1.01, 1.5, 3.0, 10.0, 100.0, 1000.0]:
        wv = math.sqrt(Kv * Kv - 1.0)
        th_hopf = math.pi - math.acos(1.0 / Kv)
        for th in [
            1e-4,
            0.1,
            0.5,
            math.pi / 2.0 - 1e-6,
            math.pi / 2.0,
            math.pi / 2.0 + 1e-6,
            0.5 * (math.pi / 2.0 + th_hopf),
            th_hopf - 1e-4,
        ]:
            if th <= 0.0 or th >= th_hopf:
                continue
            tv = th / wv
            if tv > 10.0:
                continue
            num1, den1 = 1.0 + Kv * math.sin(th) / wv, 1.0 + Kv * math.cos(th)
            num2, den2 = 1.0 + Kv * math.sinh(tv), 1.0 + Kv * math.cosh(tv)
            _check(den1 > 0.0 and den2 > 0.0, "K>1 denominators must be positive on stable branch")
            dv = num1 * den2 - num2 * den1
            gap = (num1 / den1) - (num2 / den2)
            _check(dv > 0.0 and gap > 0.0, "K>1 strict dominance I > I_1 failed at edge point")
            if th >= math.pi / 2.0:
                _check(num1 > 1.0 and den1 <= 1.0 + 1e-12 * Kv and den2 > num2 > 0.0, "K>1 vartheta >= pi/2 factor bound failed")
            else:
                Av = math.sin(th) / wv - math.cos(th) + math.exp(-tv)
                Bv = (math.sin(th) / wv) * math.cosh(tv) - math.cos(th) * math.sinh(tv)
                _check(abs(dv - Kv * (Av + Kv * Bv)) < 1e-11 * (1.0 + abs(dv)), "K>1 numerical decomposition mismatch")
                _check(math.tan(th) / wv > tv > math.tanh(tv), "K>1 tan(vartheta)/omega_k > tau > tanh(tau) chain failed")
                _check(Av > 0.0 and Bv > 0.0, "K>1 A > 0 and B > 0 failed")
            min_delta = min(min_delta, dv)
            min_gap = min(min_gap, gap)
            pts_checked += 1

    return {
        "symbolic_identities_verified": True,
        "edge_points_checked": pts_checked,
        "min_delta": min_delta,
        "min_I_minus_I1": min_gap,
    }


def kb_v2_local_supremum_symbolic_audit():
    """Section 2 (SymPy proof): V_2(kappa, El, tau_0) > V_{2,lower}(kappa, u_El) > 0 for all kappa > 0, u_El >= 0."""
    kap_s = sp.Symbol("kappa", positive=True)
    u_el_s = sp.Symbol("u_El", nonnegative=True)
    exp_ct_s = sp.Symbol("exp_minus_c_tau0", positive=True)

    el2_s = (kap_s / (1 + kap_s)) * u_el_s / (1 + u_el_s)
    et_s = sp.simplify((el2_s * (1 + kap_s) * (2 + kap_s) + kap_s**2) / (2 * kap_s * (1 + kap_s)))
    c_s = 1 + kap_s
    K2_s = sp.Rational(1, 2) * (el2_s - 1)
    I1_c = -kap_s * et_s / (c_s + 1)
    ISy1_c = sp.Rational(1, 2) * kap_s**2 / (c_s * (c_s + 1))

    V2_full_s = (
        sp.Rational(1, 2) * el2_s * I1_c
        + K2_s * I1_c
        + kap_s * et_s / (c_s + 1) ** 2
        + sp.Rational(1, 2) * kap_s**2 * et_s**2 / (c_s + 1) ** 2
        + kap_s**2 * (c_s + 2) / (2 * c_s * (c_s + 1) ** 2)
        + 2 * K2_s * ISy1_c
        - kap_s**2 * (2 * c_s + 1) / (2 * c_s**2 * (c_s + 1) ** 2)
        - kap_s**3 * (et_s - exp_ct_s / c_s**2) / (2 * (c_s**2 - 1) * (c_s + 1))
    )
    V2_drop_s = V2_full_s.subs(exp_ct_s, 0)
    exp_term_expected = kap_s**2 * exp_ct_s / (2 * (kap_s + 1) ** 2 * (kap_s + 2) ** 2)
    _check(
        sp.simplify((V2_full_s - V2_drop_s) - exp_term_expected) == 0,
        "V_2 exponential drop term identity failed",
    )

    V2_lo_s = kap_s * (
        kap_s**3 * (1 + 4 * u_el_s)
        + 4 * kap_s**2 * (1 + 5 * u_el_s + u_el_s**2)
        + 12 * kap_s * u_el_s * (2 + u_el_s)
        + 16 * u_el_s * (1 + u_el_s)
    ) / (8 * (1 + kap_s) ** 4 * (2 + kap_s) ** 2 * (1 + u_el_s) ** 2)

    expected_num = kap_s**2 * (
        4 * kap_s**3 * u_el_s
        + kap_s**3
        + 4 * kap_s**2 * u_el_s**2
        + 20 * kap_s**2 * u_el_s
        + 4 * kap_s**2
        + 12 * kap_s * u_el_s**2
        + 24 * kap_s * u_el_s
        + 16 * u_el_s**2
        + 16 * u_el_s
    )
    expected_den = 8 * (kap_s + 1) ** 4 * (kap_s + 2) * (u_el_s + 1) ** 2
    _check(
        sp.simplify((V2_drop_s - V2_lo_s) - expected_num / expected_den) == 0,
        "V_{2,drop} - V_{2,lower} positive rational factorization failed",
    )
    poly_gap = sp.Poly(sp.expand(expected_num), kap_s, u_el_s)
    gap_coeffs = [int(c) for c in poly_gap.coeffs()]
    _check(len(gap_coeffs) == 9 and all(c > 0 for c in gap_coeffs), "V_{2,drop} - V_{2,lower} coefficients must all be > 0")
    _check(
        sp.simplify((V2_drop_s - V2_lo_s).subs(u_el_s, 0) - kap_s**4 * (kap_s + 4) / (8 * (kap_s + 1) ** 4 * (kap_s + 2))) == 0,
        "V_{2,drop} - V_{2,lower} at u_El=0 reduction failed",
    )
    v2_bdy = kap_s / (2 * (1 + kap_s) ** 2)
    v2_lo_inf = kap_s * (kap_s**2 + 3 * kap_s + 4) / (2 * (1 + kap_s) ** 4 * (2 + kap_s) ** 2)
    bdy_gap_expected = kap_s**2 * (kap_s + 3) * (kap_s**2 + 3 * kap_s + 3) / (2 * (1 + kap_s) ** 4 * (2 + kap_s) ** 2)
    _check(
        sp.simplify((v2_bdy - v2_lo_inf) - bdy_gap_expected) == 0,
        "Critical boundary El^2=kappa/(1+kappa) V_2 gap factorization failed",
    )
    return {
        "symbolic_rational_factorization_verified": True,
        "positive_numerator_terms": len(gap_coeffs),
        "critical_boundary_gap_verified": True,
    }


def kb_small_kappa_asymptotic_audit():
    """Section 2 (Exact rational series): kappa -> 0+ at El=0 gives K^2(K+3)/(2(K+2)^3)*kappa^3 - K^2/(4(K+2)^2)*kappa^4*ln(1/kappa) + O(kappa^4)."""
    n_ord = 6

    def add_s(a, b):
        return [a[i] + b[i] for i in range(n_ord)]

    def sub_s(a, b):
        return [a[i] - b[i] for i in range(n_ord)]

    def sc_s(c, a):
        return [c * a[i] for i in range(n_ord)]

    def mul_s(a, b):
        out = [Fraction(0)] * n_ord
        for i in range(n_ord):
            if a[i] == 0:
                continue
            for j in range(n_ord - i):
                out[i + j] += a[i] * b[j]
        return out

    def inv_s(a):
        a0 = a[0]
        out = [Fraction(0)] * n_ord
        out[0] = Fraction(1) / a0
        for k_idx in range(1, n_ord):
            s_acc = sum(a[j] * out[k_idx - j] for j in range(1, k_idx + 1))
            out[k_idx] = -s_acc / a0
        return out

    def sqrt_1p(u):
        out = [Fraction(1)] + [Fraction(0)] * (n_ord - 1)
        for k_idx in range(1, n_ord):
            s_acc = sum(out[j] * out[k_idx - j] for j in range(1, k_idx))
            out[k_idx] = (u[k_idx] - s_acc) / 2
        return out

    def const_s(c):
        return [Fraction(c)] + [Fraction(0)] * (n_ord - 1)

    sample_K = [Fraction(1, 10), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3), Fraction(5)]
    max_num_rel_err_at_1e_3 = 0.0
    for Kv in sample_K:
        c1 = const_s(1)
        c2 = [1 + Kv, Fraction(1)] + [Fraction(0)] * (n_ord - 2)
        g = [Fraction(0), Kv] + [Fraction(0)] * (n_ord - 2)
        b_sum = add_s(mul_s(c1, c1), mul_s(c2, c2))
        diff_c = sub_s(mul_s(c2, c2), mul_s(c1, c1))
        disc_sq = add_s(mul_s(diff_c, diff_c), sc_s(Fraction(4), mul_s(g, g)))
        d0 = disc_sq[0]
        u_d = sc_s(Fraction(1) / d0, sub_s(disc_sq, const_s(d0)))
        disc = sc_s(Kv * (Kv + 2), sqrt_1p(u_d))
        l1_sq = sc_s(Fraction(1, 2), add_s(b_sum, disc))
        l2_sq = sc_s(Fraction(1, 2), sub_s(b_sum, disc))
        l1 = sc_s(1 + Kv, sqrt_1p(sc_s(Fraction(1) / ((1 + Kv) ** 2), sub_s(l1_sq, const_s((1 + Kv) ** 2)))))
        l2 = sqrt_1p(sub_s(l2_sq, const_s(1)))

        def eval_series(e1_val: Fraction, log_val: Fraction):
            ch1 = const_s(Fraction(1, 2) * (1 + e1_val))
            sh1 = const_s(Fraction(1, 2) * (1 - e1_val))
            al1 = mul_s(sc_s(Fraction(-1), add_s(add_s(l1_sq, mul_s(c1, c2)), g)), inv_s(mul_s(add_s(c1, c2), l1)))
            S1, dS1, ddS1 = ch1, mul_s(l1, sh1), mul_s(l1_sq, ch1)
            D1, dD1, ddD1 = mul_s(al1, sh1), mul_s(mul_s(al1, l1), ch1), mul_s(mul_s(al1, l1_sq), sh1)

            dl2 = sub_s(l2, const_s(1))
            dl2_log = sc_s(log_val, dl2)
            exp_m = add_s(sub_s(const_s(1), dl2_log), sc_s(Fraction(1, 2), mul_s(dl2_log, dl2_log)))
            k_half = [Fraction(0), Fraction(1, 2)] + [Fraction(0)] * (n_ord - 2)
            one_pk = [Fraction(1), Fraction(1)] + [Fraction(0)] * (n_ord - 2)
            e2 = mul_s(mul_s(k_half, inv_s(one_pk)), exp_m)
            ch2 = sc_s(Fraction(1, 2), add_s(const_s(1), e2))
            sh2_over_l2 = mul_s(sc_s(Fraction(1, 2), sub_s(const_s(1), e2)), inv_s(l2))
            lal2 = mul_s(sc_s(Fraction(-1), add_s(add_s(l2_sq, mul_s(c1, c2)), g)), inv_s(add_s(c1, c2)))
            S2, dS2, ddS2 = ch2, mul_s(l2_sq, sh2_over_l2), mul_s(l2_sq, ch2)
            D2, dD2, ddD2 = mul_s(lal2, sh2_over_l2), mul_s(lal2, ch2), mul_s(mul_s(lal2, l2_sq), sh2_over_l2)

            r10, r11 = sub_s(dD1, dS1), sub_s(dD2, dS2)
            r20 = sub_s(sc_s(Fraction(1, 2), mul_s(add_s(c1, c2), sub_s(ddS1, ddD1))), sc_s(Fraction(1, 2), mul_s(g, add_s(dS1, dD1))))
            r21 = sub_s(sc_s(Fraction(1, 2), mul_s(add_s(c1, c2), sub_s(ddS2, ddD2))), sc_s(Fraction(1, 2), mul_s(g, add_s(dS2, dD2))))
            det = sub_s(mul_s(r10, r21), mul_s(r11, r20))
            idet = inv_s(det)
            A1, A2 = mul_s(r11, idet), mul_s(sc_s(Fraction(-1), r10), idet)
            J0 = sc_s(Fraction(1, 2), add_s(mul_s(A1, sub_s(S1, D1)), mul_s(A2, sub_s(S2, D2))))
            J2 = sc_s(Fraction(-1, 2), add_s(mul_s(A1, sub_s(ddS1, ddD1)), mul_s(A2, sub_s(ddS2, ddD2))))
            V = add_s(mul_s(add_s(mul_s(c2, c2), sc_s(Fraction(1) / (Kv * (Kv + 2)), mul_s(g, g))), J0), J2)
            return sub_s(V, const_s(1))

        v_l0 = eval_series(Fraction(0), Fraction(0))
        v_l1 = eval_series(Fraction(0), Fraction(1))
        v_e1 = sub_s(eval_series(Fraction(1), Fraction(0)), v_l0)
        pred_c3 = (Kv**2 * (Kv + 3)) / (2 * (Kv + 2) ** 3)
        pred_c4_ln = -(Kv**2) / (4 * (Kv + 2) ** 2)
        _check(v_l0[0] == 0 and v_l0[1] == 0 and v_l0[2] == 0, "Small-kappa O(kappa^0..2) terms must vanish identically")
        _check(v_l0[3] == pred_c3, "Small-kappa O(kappa^3) coefficient mismatch")
        _check((v_l1[4] - v_l0[4]) == pred_c4_ln, "Small-kappa O(kappa^4 ln(1/kappa)) coefficient mismatch")
        _check(all(v_e1[i] == 0 for i in range(4)), "Mode-1 exp(-l1*tau_0) coefficient must vanish through O(kappa^3)")

        kf = 1e-3
        kf_f = float(Kv)
        mt_f = 0.5 * kf_f * (kf_f + 2.0)
        t0_f = kb_dimless_tau0(kf, 0.0)
        num_ex = kb_dimless_V_excess(kf, 0.0, mt_f, None)
        asymp_terms = float(pred_c3) * (kf ** 3) + float(pred_c4_ln) * (kf ** 4) * t0_f + float(v_l0[4]) * (kf ** 4)
        rel_err = abs(num_ex - asymp_terms) / abs(num_ex)
        _check(rel_err < 1e-3, "Small-kappa numerical vs asymptotic expansion mismatch at kappa=1e-3")
        max_num_rel_err_at_1e_3 = max(max_num_rel_err_at_1e_3, rel_err)

    return {
        "exact_rational_series_verified": True,
        "rational_K_nodes_checked": len(sample_K),
        "max_asymptotic_rel_err_at_kappa_1e_3": round(max_num_rel_err_at_1e_3, 8),
    }


def kb_general_theorem_audit():
    t0_kb = kb_dimless_tau0(3.0, 0.5)
    mu_kb = kb_dimless_m_useful(3.0, 0.5)
    v2_kb = kb_dimless_V2_closed(3.0, 0.5, t0_kb)
    v2_lo_kb = kb_dimless_V2_lower(3.0, 0.5)

    min_v2 = 1e9
    min_v2_gap = 1e9
    for kv in [0.05, 0.1, 0.5, 1.0, 3.0, 10.0, 100.0]:
        em = math.sqrt(kv / (1.0 + kv))
        for frac in [0.0, 0.25, 0.5, 0.8, 0.99]:
            ev = frac * em
            tv = kb_dimless_tau0(kv, ev)
            v2 = kb_dimless_V2_closed(kv, ev, tv)
            v2l = kb_dimless_V2_lower(kv, ev)
            min_v2 = min(min_v2, v2)
            min_v2_gap = min(min_v2_gap, v2 - v2l)

    stable_checked = 0
    unstable_skipped = 0
    min_stable_excess = 1e9
    for kv in [0.05, 0.5, 3.0, 10.0, 30.0]:
        em = math.sqrt(kv / (1.0 + kv))
        for frac in [0.0, 0.5, 0.95, 1.01]:
            ev = frac * em
            tv = max(0.0, kb_dimless_tau0(kv, ev))
            for mt in [1e-3, 0.1, 1.0, 10.0, 50.0]:
                th = kb_dimless_hopf_2d(kv, ev, mt)
                if th is not None and tv >= th:
                    unstable_skipped += 1
                    continue
                ex = kb_dimless_V_excess(kv, ev, mt, None)
                stable_checked += 1
                if ex < min_stable_excess:
                    min_stable_excess = ex

    art_t0 = kb_dimless_tau0(10.0, 0.0)
    art_th = kb_dimless_hopf_2d(10.0, 0.0, 50.0)

    # Extreme large-kappa / tiny-m_tilde corner where naive float64 quadrature suffered cancellation:
    ck_kap, ck_el, ck_mt = 954.350833, 0.0, 1.01e-4
    ck_t0 = kb_dimless_tau0(ck_kap, ck_el)
    ck_ex = kb_dimless_V_excess(ck_kap, ck_el, ck_mt, None)
    ck_asymp = (ck_mt * ck_mt) * kb_dimless_V2_closed(ck_kap, ck_el, ck_t0)
    _check(ck_ex > 1e-9 and abs(ck_ex - ck_asymp) / ck_asymp < 5e-4, "Quadrature-free corner check failed")

    # Near-degenerate small-(kappa, m_tilde) regressions where raw float64 suffered lambda_1 ~ lambda_2 collinearity:
    for nd_kap, nd_el, nd_mt in [
        (1e-3, 0.0, 1e-2),
        (1e-3, 0.0, 1e-3),
        (1e-4, 0.0, 1e-4),
        (2.0172865075260472e-05, 0.002855366466108998, 0.0001068311467643802),
    ]:
        nd_t0 = kb_dimless_tau0(nd_kap, nd_el)
        nd_ex = kb_dimless_V_excess(nd_kap, nd_el, nd_mt, None)
        nd_vr = kb_dimless_V_ratio(nd_kap, nd_el, nd_mt, nd_t0)
        _check(nd_ex > 0.0 and nd_vr >= 1.0, f"Near-degenerate positivity check failed at {(nd_kap, nd_el, nd_mt)}")
    nd_asymp = (0.0001068311467643802 ** 2) * kb_dimless_V2_closed(
        2.0172865075260472e-05, 0.002855366466108998, kb_dimless_tau0(2.0172865075260472e-05, 0.002855366466108998)
    )
    _check(
        abs(kb_dimless_V_excess(2.0172865075260472e-05, 0.002855366466108998, 0.0001068311467643802, None) - nd_asymp) / nd_asymp < 1e-3,
        "Near-degenerate small-kappa asymptotic agreement failed",
    )

    # Reproducible 5,000-trial log-uniform random stable sweep across kappa in [1e-5, 1e5], m_tilde in [1e-4, 1e4]:
    rng = random.Random(20261226)
    rnd_stable = 0
    rnd_min_ex = 1e9
    for _ in range(5000):
        kp = 10.0 ** rng.uniform(-5.0, 5.0)
        em = math.sqrt(kp / (1.0 + kp))
        ev = em * rng.uniform(0.0, 0.9999)
        mv = 10.0 ** rng.uniform(-4.0, 4.0)
        tv = kb_dimless_tau0(kp, ev)
        th = kb_dimless_hopf_2d(kp, ev, mv)
        if th is not None and tv >= th - 1e-9:
            continue
        rnd_stable += 1
        ex_r = kb_dimless_V_excess(kp, ev, mv, None)
        if ex_r < rnd_min_ex:
            rnd_min_ex = ex_r
    _check(rnd_stable == 4183 and rnd_min_ex > 4e-21, "Random 5,000-trial stable sweep non-crossing check failed")

    # Critical-boundary nextafter witnesses where float64 kb_dimless_tau0 collapses to 0.0 while true tau_0 > 0:
    na1_kap = 2.0e13
    na1_el = math.nextafter(math.sqrt(na1_kap / (1.0 + na1_kap)), 0.0)
    na1_mt = 1.0e-3
    _check(kb_dimless_hopf_2d(na1_kap, na1_el, na1_mt) is None, "nextafter witness 1 must be unconditionally stable")
    _check(kb_dimless_tau0(na1_kap, na1_el) == 0.0, "nextafter witness 1 must exercise float64 tau_0 == 0.0 collapse")
    _check(kb_dimless_V_excess(na1_kap, na1_el, na1_mt, 0.0) < -6e-20, "Zero-delay excess on useful witness 1 must be negative")
    _check(kb_dimless_V_excess(na1_kap, na1_el, na1_mt, None) > 2.5e-20, "Exact Decimal tau_0 excess on witness 1 must be positive")

    na2_kap = 3.0
    na2_el = math.sqrt(3.0 / 4.0)  # IEEE-754 float64 satisfies na2_el^2 < 3/4 by 8.69e-17, yet kb_dimless_tau0 == 0.0
    na2_mt = 1.0e-17
    _check(kb_dimless_tau0(na2_kap, na2_el) == 0.0, "nextafter witness 2 must exercise float64 tau_0 == 0.0 collapse")
    _check(kb_dimless_V_excess(na2_kap, na2_el, na2_mt, 0.0) < -4e-34, "Zero-delay excess on useful witness 2 must be negative")
    _check(abs(kb_dimless_V_excess(na2_kap, na2_el, na2_mt, None) - 9.375e-36) < 1e-45, "Exact Decimal tau_0 excess on witness 2 mismatch")

    # Strict tolerance-free IEEE-754 threshold & nextafter domain contract on kb_dimless_V2_lower:
    for kv in [0.05, 0.1, 0.5, 1.0, 3.0, 10.0, 100.0]:
        emax2_k = kv / (1.0 + kv)
        em_k = math.sqrt(emax2_k)
        v2_thr_k = kb_dimless_V2_lower_threshold(kv)
        _check(v2_thr_k == kb_dimless_V2_lower_at_threshold(kv) > 0.0, "Threshold helper positivity/alias check failed")
        _check(kb_dimless_V2_closed(kv, em_k, 0.0) > v2_thr_k > 0.0, f"Threshold V_2 > V_{{2,lower,thr}} failed at kappa={kv}")
        em_lo_k = math.nextafter(em_k, -math.inf)
        em_hi_k = math.nextafter(em_k, math.inf)
        _check(kb_dimless_V2_closed(kv, em_lo_k, 0.0) > kb_dimless_V2_lower(kv, em_lo_k) > 0.0, f"Sub-threshold nextafter failed at kappa={kv}")
        for sup_el in (em_hi_k,):
            raised_sup = False
            try:
                kb_dimless_V2_lower(kv, sup_el)
            except ValueError:
                raised_sup = True
            _check(raised_sup, f"kb_dimless_V2_lower must reject nextafter super-threshold El at kappa={kv}")
        if em_k * em_k > emax2_k:
            raised_ulp = False
            try:
                kb_dimless_V2_lower(kv, em_k)
            except ValueError:
                raised_ulp = True
            _check(raised_ulp, f"kb_dimless_V2_lower must reject +1 ULP sqrt(emax2) at kappa={kv}")
        elif em_k * em_k == emax2_k:
            _check(kb_dimless_V2_lower(kv, em_k) == v2_thr_k, f"Exact float threshold match failed at kappa={kv}")

    # Super-threshold counterexamples where V_2(kappa, El, 0) < V_{2,lower,thr} (and negative for El > 1):
    thr_1 = kb_dimless_V2_lower_threshold(1.0)
    for cex_el in (0.95, 0.98, 1.0, 2.0):
        _check(kb_dimless_V2_closed(1.0, cex_el, 0.0) < thr_1, f"Super-threshold counterexample V_2 < thr failed at El={cex_el}")
        raised_cex = False
        try:
            kb_dimless_V2_lower(1.0, cex_el)
        except ValueError:
            raised_cex = True
        _check(raised_cex, f"kb_dimless_V2_lower must reject super-threshold El={cex_el}")

    return {
        "kb_dimless_tau0": round(t0_kb, 10),
        "kb_dimless_m_useful_times_2": round(2.0 * mu_kb, 8),
        "kb_V2_closed": round(v2_kb, 10),
        "kb_V2_lower": round(v2_lo_kb, 10),
        "min_V2_on_grid": min_v2,
        "min_V2_minus_V2_lower": min_v2_gap,
        "stable_triples_checked": stable_checked,
        "unstable_triples_skipped": unstable_skipped,
        "min_stable_V_ratio_minus_1": min_stable_excess,
        "random_sweep_stable_points": rnd_stable,
        "random_sweep_min_V_ratio_minus_1": rnd_min_ex,
        "stability_artifact_k10_El0_m50": {
            "tau_0": round(art_t0, 6),
            "tau_hopf_2d": round(art_th, 6),
            "is_unstable_at_tau0": bool(art_t0 >= art_th),
        },
        "quad_cancellation_corner_check": {
            "kappa": ck_kap,
            "El": ck_el,
            "m_tilde": ck_mt,
            "closed_form_V_ratio_minus_1": ck_ex,
            "asymptotic_V2_m_sq": ck_asymp,
        },
        "v2_local_supremum_symbolic_proof": kb_v2_local_supremum_symbolic_audit(),
        "small_kappa_asymptotic_proof": kb_small_kappa_asymptotic_audit(),
        "kuchler_mensch_1d": kb_1d_kuchler_mensch_audit(),
        "kuchler_mensch_1d_k_le_1_and_step2_proof": kb_1d_k_le_1_and_step2_proof_audit(),
        "kuchler_mensch_1d_k_gt_1_proof": kb_1d_k_gt_1_step1_proof_audit(),
    }


# ---------------------------------------------------------------------------
# Section 3A: 1D M=24 Sequestration-Coupled Ring Oscillator
# (Rank-1 Matrix Determinant Lemma, Filter U-Minimum, Cutoff, and RK4)
# ---------------------------------------------------------------------------
M = 24
PHOS = {0, 1}
SEQ = set(range(12, 18))
C_A = 1.0
V_A = 6.0
ALPHA = 0.99


def ring_max_coherence(m=M):
    return 1.0 / math.tan(math.pi / m)


def r1_to_k_ratio(r1, m=M):
    t = r1 / ring_max_coherence(m)
    return (1.0 - t) / (1.0 + t)


def build_kai_matrices(r1, c_a=C_A, v_a=V_A, alpha=ALPHA):
    kp = 1.0
    km = r1_to_k_ratio(r1, M)
    ws = np.zeros((M, M))
    wp = np.zeros((M, M))
    for j in range(M):
        jn = (j + 1) % M
        jp = (j - 1) % M
        ws[jn, j] += kp
        ws[jp, j] += km
        ws[j, j] -= (kp + km)
        if j in PHOS:
            wp[jn, j] -= (alpha / c_a) * kp
            wp[j, j] += (alpha / c_a) * kp
    v = np.array([v_a if i in SEQ else 0.0 for i in range(M)])
    return ws, wp, v


def kai_fixed_point(ws, wp, v, c_a=C_A):
    def stat(c):
        A = ws + c * wp
        A[-1, :] = 1.0
        b = np.zeros(M)
        b[-1] = 1.0
        return np.linalg.solve(A, b)

    lo, hi = 0.0, c_a
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        xm = stat(mid)
        if min(float(v @ xm), c_a) - mid > 0.0:
            lo = mid
        else:
            hi = mid
    c_star = 0.5 * (lo + hi)
    x_star = stat(c_star)
    sat = float(v @ x_star) >= c_a - 1e-12
    j0 = ws + c_star * wp
    u = wp @ x_star
    return x_star, c_star, sat, j0, u


def G_kai(s, j0, u, v):
    return complex(v @ np.linalg.solve(s * np.eye(M) - j0, u))


def is_unstable_nyquist(r1, H_func):
    ws, wp, v = build_kai_matrices(r1)
    _, _, sat, j0, u = kai_fixed_point(ws, wp, v)
    if sat:
        return False
    w_grid = np.concatenate([np.linspace(1e-5, 0.6, 500), np.linspace(0.6, 3.0, 150)])
    vals = np.array([1.0 - H_func(1j * w) * G_kai(1j * w, j0, u, v) for w in w_grid])
    ang = np.unwrap(np.angle(vals))
    n_rhp = -int(round((ang[-1] - ang[0]) / math.pi))
    return n_rhp > 0


def find_r1_star_nyquist(H_func, r1_lo=0.4, r1_hi=7.55):
    grid = np.linspace(r1_lo, r1_hi, 72)
    first_u = None
    for i, r in enumerate(grid):
        if is_unstable_nyquist(r, H_func):
            first_u = i
            break
    if first_u is None:
        return None, None, None
    lo, hi = grid[max(0, first_u - 1)], grid[first_u]
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        if is_unstable_nyquist(mid, H_func):
            hi = mid
        else:
            lo = mid
    r1s = 0.5 * (lo + hi)
    ws, wp, v = build_kai_matrices(r1s)
    _, _, _, j0, u = kai_fixed_point(ws, wp, v)
    w_grid = np.linspace(0.01, 1.5, 1200)
    dists = [abs(1.0 - H_func(1j * w) * G_kai(1j * w, j0, u, v)) for w in w_grid]
    w_star = float(w_grid[int(np.argmin(dists))])

    def res(p):
        r, w = p
        ws2, wp2, v2 = build_kai_matrices(r)
        _, _, _, j02, u2 = kai_fixed_point(ws2, wp2, v2)
        val = 1.0 - H_func(1j * w) * G_kai(1j * w, j02, u2, v2)
        return [val.real, val.imag]

    sol = root(res, [r1s, w_star], tol=1e-11)
    if sol.success and abs(sol.x[0] - r1s) < 0.05:
        r1s, w_star = float(sol.x[0]), float(sol.x[1])
    return r1s, w_star, 2.0 * math.pi / w_star


def rk4_growth_check(r1, tau_fb=0.0, tau_f=0.0, t_total=1200.0, dt=0.08):
    ws, wp, v = build_kai_matrices(r1)
    xs, cs, _, _, _ = kai_fixed_point(ws, wp, v)
    obs_w = np.array([math.sin(2.0 * math.pi * i / M) for i in range(M)])
    obs_star = float(obs_w @ xs)
    x = xs + 1e-4 * obs_w
    x = x / np.sum(x)
    c_hat = cs
    steps = int(t_total / dt)
    ds = int(round(tau_fb / dt))
    bl = max(1, ds + 1)
    c_buf = np.full(bl, cs)
    ptr = 0
    rec_from = int(steps * 0.80)
    omin, omax = 1e9, -1e9
    for step_idx in range(steps):
        c_now = min(float(v @ x), C_A)
        c_buf[ptr] = c_now
        c_del = c_buf[(ptr - ds) % bl]
        ptr = (ptr + 1) % bl
        if tau_f > 0.0:
            def rhs_pair(xv, ch):
                return (ws + ch * wp) @ xv, (min(float(v @ xv), C_A) - ch) / tau_f
            k1x, k1c = rhs_pair(x, c_hat)
            k2x, k2c = rhs_pair(x + 0.5 * dt * k1x, c_hat + 0.5 * dt * k1c)
            k3x, k3c = rhs_pair(x + 0.5 * dt * k2x, c_hat + 0.5 * dt * k2c)
            k4x, k4c = rhs_pair(x + dt * k3x, c_hat + dt * k3c)
            x = x + (dt / 6.0) * (k1x + 2 * k2x + 2 * k3x + k4x)
            c_hat = c_hat + (dt / 6.0) * (k1c + 2 * k2c + 2 * k3c + k4c)
        else:
            A = ws + c_del * wp
            k1 = A @ x
            k2 = A @ (x + 0.5 * dt * k1)
            k3 = A @ (x + 0.5 * dt * k2)
            k4 = A @ (x + dt * k3)
            x = x + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
        if step_idx >= rec_from:
            o = float(obs_w @ x) - obs_star
            if o < omin:
                omin = o
            if o > omax:
                omax = o
    return 0.5 * (omax - omin)


def kai_exact_audit():
    r1_0, w_0, T_0 = find_r1_star_nyquist(lambda s: 1.0)
    opt = minimize_scalar(
        lambda tf: find_r1_star_nyquist(lambda s, t=tf: 1.0 / (1.0 + s * t))[0],
        bounds=(4.0, 10.0),
        method="bounded",
        options={"xatol": 1e-3},
    )
    tau_f_opt = float(opt.x)
    r1_f_opt = float(opt.fun)

    r1_50, _, _ = find_r1_star_nyquist(lambda s: 1.0 / (1.0 + s * 50.0))
    r1_55, _, _ = find_r1_star_nyquist(lambda s: 1.0 / (1.0 + s * 55.0))
    tau_f_cut = brentq(
        lambda tf: (1.0 if is_unstable_nyquist(7.55, lambda s, t=tf: 1.0 / (1.0 + s * t)) else -1.0),
        50.0,
        55.0,
        xtol=1e-3,
    )

    rk4_checks = []
    for name, tfb, tf in [("base", 0.0, 0.0), ("delay_6", 6.0, 0.0), ("filter_opt", 0.0, tau_f_opt), ("filter_20", 0.0, 20.0)]:
        H = (lambda s, t=tf: 1.0 / (1.0 + s * t)) if tf > 0 else (lambda s, t=tfb: np.exp(-s * t))
        r1s, ws_v, Ts = find_r1_star_nyquist(H)
        tt = 2200.0 if tf >= 15.0 else 1200.0
        amp_lo = rk4_growth_check(r1s - 0.15, tau_fb=tfb, tau_f=tf, t_total=tt)
        amp_hi = rk4_growth_check(r1s + 0.15, tau_fb=tfb, tau_f=tf, t_total=tt)
        rk4_checks.append({
            "case": name,
            "R1_star": round(r1s, 6),
            "T_star": round(Ts, 3),
            "amp_below": round(amp_lo, 6),
            "amp_above": round(amp_hi, 6),
            "pass": bool(amp_lo < 5e-4 and amp_hi > 1e-2),
        })

    return {
        "base_R1_star": round(r1_0, 6),
        "base_T_star": round(T_0, 3),
        "ring_ceiling_M24": round(ring_max_coherence(M), 6),
        "filter_U_min_tau_f": round(tau_f_opt, 4),
        "filter_U_min_R1_star": round(r1_f_opt, 6),
        "filter_R1_at_50": round(r1_50, 6) if r1_50 else None,
        "filter_R1_at_55": round(r1_55, 6) if r1_55 else None,
        "filter_cutoff_tau_f_at_R1_7_55": round(tau_f_cut, 4),
        "rk4_checks": rk4_checks,
    }


# ---------------------------------------------------------------------------
# Section 3B: 2D M=196 (7x7x4) Chiral Sequestration Lattice (rho in {2,3,4,5})
# ---------------------------------------------------------------------------
def build_W_2d_m196(mu: float, rho: float = 2.0, gamma: float = 1.0):
    M2 = 196
    W = np.zeros((M2, M2), dtype=float)
    Wp = np.zeros((M2, M2), dtype=float)
    g_in = gamma * math.exp(-rho)
    g_in_rev = 0.0 if math.isinf(mu) else gamma * math.exp(-(mu + rho))
    g_ex = gamma
    g_ex_rev = 0.0 if math.isinf(mu) else gamma * math.exp(-mu)

    def idx(x, y, site_state):
        return (x * 7 + y) * 4 + site_state

    def add_edge(mat, j, i, rate):
        mat[i, j] += rate
        mat[j, j] -= rate

    for x in range(7):
        for y in range(7):
            for site_state in range(4):
                sn = (site_state + 1) % 4
                add_edge(W, idx(x, y, site_state), idx(x, y, sn), g_in)
                add_edge(W, idx(x, y, sn), idx(x, y, site_state), g_in_rev)
            delta_g = g_in - g_in_rev
            add_edge(Wp, idx(x, y, 0), idx(x, y, 1), -delta_g)
            if x < 6:
                add_edge(W, idx(x, y, 1), idx(x + 1, y, 0), g_ex)
                add_edge(W, idx(x + 1, y, 0), idx(x, y, 1), g_ex_rev)
            if y < 6:
                add_edge(W, idx(x, y, 2), idx(x, y + 1, 1), g_ex)
                add_edge(W, idx(x, y + 1, 1), idx(x, y, 2), g_ex_rev)
            if x > 0:
                add_edge(W, idx(x, y, 3), idx(x - 1, y, 2), g_ex)
                add_edge(W, idx(x - 1, y, 2), idx(x, y, 3), g_ex_rev)
            if y > 0:
                add_edge(W, idx(x, y, 0), idx(x, y - 1, 3), g_ex)
                add_edge(W, idx(x, y - 1, 3), idx(x, y, 0), g_ex_rev)
    return W, Wp


def make_v_vec_2d():
    v = np.zeros(196, dtype=float)
    for x in range(7):
        for y in range(7):
            for site_state in range(4):
                if (x == 0 and 1 <= y <= 5) or (x == 0 and y == 6 and site_state in (3, 0)):
                    v[(x * 7 + y) * 4 + site_state] = 6.0
    return v


def stationary_2d(mat):
    A = mat.copy()
    A[-1, :] = 1.0
    b = np.zeros(mat.shape[0], dtype=float)
    b[-1] = 1.0
    return np.linalg.solve(A, b)


def single_R1_2d(W):
    ev = np.linalg.eigvals(W)
    order = np.argsort(ev.real)[::-1]
    for k in order[1:]:
        if abs(ev[k].imag) > 1e-10:
            lam = ev[k]
            return abs(lam.imag) / (-lam.real), lam
    return 0.0, 0.0j


def fixed_point_2d(W, Wp, v, c_a=1.0):
    lo, hi = 0.0, c_a - 1e-12
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        xm = stationary_2d(W + mid * Wp)
        if min(float(v @ xm), c_a) - mid > 0.0:
            lo = mid
        else:
            hi = mid
    c_star = 0.5 * (lo + hi)
    xs = stationary_2d(W + c_star * Wp)
    sat = float(v @ xs) >= c_a - 1e-12
    j0 = W + c_star * Wp
    u = Wp @ xs
    return xs, c_star, sat, j0, u


def aug_jac_max_re_2d(mu, tau_f, v, rho=2.0, c_a=1.0):
    W, Wp = build_W_2d_m196(mu, rho=rho)
    xs, cs, sat, j0, u = fixed_point_2d(W, Wp, v, c_a=c_a)
    if sat:
        ev = np.linalg.eigvals(j0)
    elif tau_f <= 0.0:
        ev = np.linalg.eigvals(j0 + np.outer(u, v))
    else:
        J = np.zeros((197, 197), dtype=float)
        J[:196, :196] = j0
        J[:196, 196] = u
        J[196, :196] = v / tau_f
        J[196, 196] = -1.0 / tau_f
        ev = np.linalg.eigvals(J)
    nz = ev[np.abs(ev) > 1e-8]
    dom = nz[np.argmax(nz.real)]
    return float(dom.real), abs(float(dom.imag)), cs, sat


def kai2d_m196_rho_sweep_audit():
    """Section 3B: 197x197 augmented-Jacobian verification across rho in {2.0, 3.0, 4.0, 5.0}."""
    v = make_v_vec_2d()
    cot_28 = 1.0 / math.tan(math.pi / 28.0)
    # Verified critical points (rho, mu_c_base, tau_f_opt, mu_opt, tau_f_cutoff)
    specs = [
        (2.0, 2.72515277, 11.384400, 2.662538, 142.934235),
        (3.0, 2.35196100, 18.386424, 2.334178, 605.693837),
        (4.0, 2.25006000, 38.731670, 2.239827, 2027.977910),
        (5.0, 2.21621800, 94.707929, 2.208031, 6007.189458),
    ]
    rows = []
    for rho, mu_c, tf_opt, mu_opt, tf_cut in specs:
        W_inf, Wp_inf = build_W_2d_m196(float("inf"), rho=rho)
        r1_max, _ = single_R1_2d(W_inf)
        _, c_inf, sat_inf, _, _ = fixed_point_2d(W_inf, Wp_inf, v)

        re_b, im_b, c_b, sat_b = aug_jac_max_re_2d(mu_c, 0.0, v, rho=rho)
        W_b, _ = build_W_2d_m196(mu_c, rho=rho)
        r1_b, lam_b = single_R1_2d(W_b)
        T0_single = 2.0 * math.pi / abs(lam_b.imag)

        re_o, im_o, c_o, sat_o = aug_jac_max_re_2d(mu_opt, tf_opt, v, rho=rho)
        W_o, _ = build_W_2d_m196(mu_opt, rho=rho)
        r1_o, _ = single_R1_2d(W_o)

        re_cut, im_cut, c_cut, sat_cut = aug_jac_max_re_2d(40.0, tf_cut, v, rho=rho)

        rows.append({
            "rho": rho,
            "R1_max_2d": round(r1_max, 6),
            "pct_of_cot_pi_28": round(100.0 * r1_max / cot_28, 2),
            "c_star_inf": round(c_inf, 6),
            "sat_inf": sat_inf,
            "base_mu_c": mu_c,
            "base_R1_star": round(r1_b, 6),
            "base_T0_single": round(T0_single, 4),
            "base_T_hopf": round(2.0 * math.pi / im_b, 4),
            "base_maxRe": re_b,
            "opt_tau_f": tf_opt,
            "opt_tau_f_over_T0": round(tf_opt / T0_single, 6),
            "opt_R1_min": round(r1_o, 6),
            "opt_delta_pct": round(100.0 * (r1_o - r1_b) / r1_b, 3),
            "opt_maxRe_197": re_o,
            "cut_tau_f": tf_cut,
            "cut_tau_f_over_T0": round(tf_cut / T0_single, 6),
            "cut_T_hopf": round(2.0 * math.pi / im_cut, 4),
            "cut_maxRe_197": re_cut,
            "cut_sat": sat_cut,
        })
    return {
        "ring_28_cot_pi_28": round(cot_28, 6),
        "rho_cross_sections": rows,
    }


def main():
    t0 = time.perf_counter()
    out = {
        "session": "delay-hopf-bridge-v1.0",
        "kb_exact": kb_exact_audit(),
        "kb_general_theorem": kb_general_theorem_audit(),
        "kaiabc_1d_m24_exact": kai_exact_audit(),
        "kaiabc_2d_m196_rho_sweep": kai2d_m196_rho_sweep_audit(),
    }
    out["elapsed_s"] = round(time.perf_counter() - t0, 3)
    print(json.dumps(out, indent=2))

    # --- Section 1 checks: Delayed Kalman-Bucy tau_0 = ln(12/7) crossover ---
    kb_res = out["kb_exact"]
    tau0 = math.log(12.0 / 7.0)
    _check(abs(kb_res["tau_0_small_m_limit"] - tau0) < 1e-8, "Section 1 tau_0_small_m_limit != ln(12/7)")
    _check(abs(kb_res["m_useful_V_tau0_eq_V0"] - 20.28718708) < 1e-5, "Section 1 m_useful mismatch")
    sm = {row["m"]: row for row in kb_res["small_m_limit_check"]}
    _check(abs(sm[1e-4]["tau_perf"] - tau0) < 2e-5, "Section 1 small-m tau_perf convergence failed")
    _check(
        sm[0.1]["tau_perf"] < sm[1e-2]["tau_perf"] < sm[1e-3]["tau_perf"] < sm[1e-4]["tau_perf"] < tau0,
        "Section 1 monotone approach from below to tau_0 failed",
    )
    mt = {row["m"]: row for row in kb_res["m_table"]}
    _check(
        abs(mt[5.0]["tau_perf"] - 0.221834) < 1e-5 and mt[5.0]["tau_perf"] < tau0 - 0.30,
        "Section 1 m=5.0 tau_perf counterexample check failed",
    )
    _check(
        mt[100.0]["tau_perf"] is None and mt[100.0]["V_tau0"] > 1.10 > 0.5,
        "Section 1 m=100.0 non-usefulness counterexample check failed",
    )

    # --- Section 2 checks: Dimensionless (kappa, El), closed-form 2D solver, and 1D / asymptotic proofs ---
    gt = out["kb_general_theorem"]
    _check(abs(gt["kb_dimless_tau0"] - tau0) < 1e-10, "Section 2 dimensionless tau_0 mismatch")
    _check(abs(gt["kb_dimless_m_useful_times_2"] - kb_res["m_useful_V_tau0_eq_V0"]) < 1e-6, "Section 2 m_useful scaling mismatch")
    _check(gt["kb_V2_closed"] > gt["kb_V2_lower"] > 0.0, "Section 2 baseline V_2 > V_{2,lower} > 0 failed")
    _check(gt["min_V2_on_grid"] > 0.0 and gt["min_V2_minus_V2_lower"] > 0.0, "Section 2 grid V_2 - V_{2,lower} > 0 failed")
    _check(gt["stable_triples_checked"] >= 90 and gt["min_stable_V_ratio_minus_1"] > 0.0, "Section 2 2D stable grid non-crossing failed")
    _check(gt["random_sweep_stable_points"] == 4183 and gt["random_sweep_min_V_ratio_minus_1"] > 0.0, "Section 2 random 2D stable sweep non-crossing failed")
    _check(gt["stability_artifact_k10_El0_m50"]["is_unstable_at_tau0"] is True, "Section 2 unstable triple classification failed")
    _check(gt["v2_local_supremum_symbolic_proof"]["symbolic_rational_factorization_verified"] is True, "Section 2 V_2 symbolic proof failed")
    _check(gt["small_kappa_asymptotic_proof"]["exact_rational_series_verified"] is True, "Section 2 small-kappa asymptotic proof failed")

    km = gt["kuchler_mensch_1d"]
    _check(km["min_step1_I_minus_I1_K_le_1"] >= 0.0, "Section 2 1D Step 1 grid non-negativity failed")
    # Discrete positive point check: K=0.5, tau=ln(2) -> I(K, tau) - I_1(K, tau) > 1e-3
    r_chk = math.sqrt(1.0 - 0.25)
    tau_chk = math.log(2.0)
    I_chk = (1.0 + 0.5 * math.sinh(r_chk * tau_chk) / r_chk) / (1.0 + 0.5 * math.cosh(r_chk * tau_chk))
    I1_chk = (1.0 + 0.5 * math.sinh(tau_chk)) / (1.0 + 0.5 * math.cosh(tau_chk))
    _check(I_chk - I1_chk > 1e-3, "Section 2 discrete K=0.5 positive gap check failed")
    _check(km["min_step2_lower_bound_minus_1"] > 0.0, "Section 2 1D Step 2 grid positivity failed")
    _check(km["min_1d_V_ratio_minus_1_all_stable"] > 0.0, "Section 2 1D global excess positivity failed")

    kle1 = gt["kuchler_mensch_1d_k_le_1_and_step2_proof"]
    _check(
        kle1["k_le_1_all_tau_positive_verified"] is True and kle1["step2_all_k_positive_verified"] is True,
        "Section 2 1D K<=1 and Step 2 symbolic proof gate failed",
    )
    kp = gt["kuchler_mensch_1d_k_gt_1_proof"]
    _check(kp["symbolic_identities_verified"] is True, "Section 2 1D K>1 symbolic proof gate failed")
    _check(
        kp["edge_points_checked"] >= 40 and kp["min_delta"] > 0.0 and kp["min_I_minus_I1"] > 0.0,
        "Section 2 1D K>1 edge-point check failed",
    )

    # --- Section 3A checks: 1D M=24 sequestration ring ---
    _check(all(c["pass"] for c in out["kaiabc_1d_m24_exact"]["rk4_checks"]), "Section 3A 1D RK4 check failed")
    _check(abs(out["kaiabc_1d_m24_exact"]["base_R1_star"] - 1.797946) < 1e-4, "Section 3A 1D base_R1_star mismatch")

    # --- Section 3B checks: 2D M=196 chiral sequestration lattice across rho in {2, 3, 4, 5} ---
    kai2d = out["kaiabc_2d_m196_rho_sweep"]
    _check(abs(kai2d["ring_28_cot_pi_28"] - 8.875245) < 1e-5, "Section 3B cot(pi/28) ceiling mismatch")
    rows = kai2d["rho_cross_sections"]
    _check(len(rows) == 4, "Section 3B expected 4 rho cross-sections")
    for row in rows:
        _check(not row["sat_inf"] and not row["cut_sat"], "Section 3B unexpected saturation at fixed point")
        _check(abs(row["base_maxRe"]) < 1e-5, "Section 3B base_maxRe exceeded 1e-5")
        _check(abs(row["opt_maxRe_197"]) < 1e-5, "Section 3B opt_maxRe_197 exceeded 1e-5")
        _check(abs(row["cut_maxRe_197"]) < 1e-5, "Section 3B cut_maxRe_197 exceeded 1e-5")
    # Topological monotonicities: R1_max_2D and cut_tau_f/T0 increase with rho, while opt_tau_f/T0 decreases
    _check(all(rows[i]["R1_max_2d"] < rows[i + 1]["R1_max_2d"] for i in range(3)), "Section 3B R1_max_2d monotonicity failed")
    _check(all(rows[i]["cut_tau_f_over_T0"] < rows[i + 1]["cut_tau_f_over_T0"] for i in range(3)), "Section 3B cut_tau_f/T0 monotonicity failed")
    _check(all(rows[i]["opt_tau_f_over_T0"] > rows[i + 1]["opt_tau_f_over_T0"] for i in range(3)), "Section 3B opt_tau_f/T0 monotonicity failed")
    _check(rows[0]["R1_max_2d"] < 3.4 and rows[3]["R1_max_2d"] > 8.1, "Section 3B R1_max_2d endpoint bounds failed")
    _check(rows[0]["cut_tau_f_over_T0"] < 0.40 and rows[3]["cut_tau_f_over_T0"] > 0.85, "Section 3B cut_tau_f/T0 endpoint bounds failed")
    print("ALL_CHECKS_PASS")


if __name__ == "__main__":
    main()
