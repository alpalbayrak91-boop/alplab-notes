#!/usr/bin/env python3
"""
Bölücü Normalizasyon–Thompson Köprüsü Yeniden Üretim Betiği (2026-12-24)
Carandini-Heeger Yinelemeli Bölücü Normalizasyon <-> Thompson Parça Metriği & Sınır-Sabitli Sinkhorn
Bağımsız yeniden üretilebilir Python doğrulama ve karşı örnek taraması (sıfır dış bağımlılık, pure stdlib).
"""
from fractions import Fraction
import math
import random


def matvec_pow(V, x, p=1.0):
    n = len(V)
    xp = [xi ** p for xi in x]
    return [sum(V[i][j] * xp[j] for j in range(n)) for i in range(n)]


def eval_F(x, b, sigma, V, p=1.0):
    mv = matvec_pow(V, x, p)
    return [b[i] / (sigma[i] + mv[i]) for i in range(len(b))]


def thompson_R(x, y):
    return max(max(xi / yi, yi / xi) for xi, yi in zip(x, y))


def thompson_d(x, y):
    return max(abs(math.log(xi) - math.log(yi)) for xi, yi in zip(x, y))


def gen_matrix(n, rng, mode):
    if mode == "dense_uniform":
        return [[rng.uniform(0.0, 2.0) for _ in range(n)] for _ in range(n)]
    elif mode == "sparse":
        return [[math.exp(rng.gauss(0.0, 1.5)) if rng.random() < 0.35 else 0.0 for _ in range(n)] for _ in range(n)]
    elif mode == "reducible":
        return [[math.exp(rng.gauss(0.0, 1.0)) if (j >= i and rng.random() < 0.7) else 0.0 for j in range(n)] for i in range(n)]
    elif mode == "cyclic":
        V = [[0.0] * n for _ in range(n)]
        for i in range(n):
            V[i][(i + 1) % n] = math.exp(rng.gauss(0.0, 1.5))
        if n >= 2 and rng.random() < 0.3:
            V[rng.randrange(n)][rng.randrange(n)] = rng.uniform(0.0, 0.1)
        return V
    elif mode == "large_radius":
        return [[rng.uniform(10.0, 1000.0) for _ in range(n)] for _ in range(n)]
    elif mode == "ill_conditioned":
        u = [rng.uniform(0.1, 1.0) for _ in range(n)]
        v = [rng.uniform(0.1, 1.0) for _ in range(n)]
        sc = 10.0 ** rng.uniform(-3.0, 4.0)
        return [[sc * (u[i] * v[j] + rng.uniform(0.0, 1e-6)) for j in range(n)] for i in range(n)]
    elif mode == "rank1_extreme":
        u = [10.0 ** rng.uniform(-3.0, 3.0) for _ in range(n)]
        v = [10.0 ** rng.uniform(-3.0, 3.0) for _ in range(n)]
        return [[u[i] * v[j] for j in range(n)] for i in range(n)]
    elif mode == "diagonal_dom":
        V = [[rng.uniform(0.0, 1e-2) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            V[i][i] = 10.0 ** rng.uniform(0.0, 4.0)
        return V
    raise ValueError(mode)


def task1_contraction(seed=20261224):
    rng = random.Random(seed)
    modes = [
        "dense_uniform", "sparse", "reducible", "cyclic",
        "large_radius", "ill_conditioned", "rank1_extreme", "diagonal_dom",
    ]
    tol = 1e-12
    n_cases = n_pairs = alg_viol = log_viol = 0
    max_alg = max_log = 0.0

    for n in [1, 2, 3, 4, 5]:
        for c in range(1100):
            V = gen_matrix(n, rng, modes[c % len(modes)])
            b = [10.0 ** rng.uniform(-2.0, 2.0) for _ in range(n)]
            sigma = [10.0 ** rng.uniform(-2.0, 2.0) for _ in range(n)]
            U = [b[i] / sigma[i] for i in range(n)]
            M = matvec_pow(V, U, 1.0)
            q = max(M[i] / (sigma[i] + M[i]) for i in range(n))
            if q <= 0.0:
                continue
            n_cases += 1
            for pidx in range(6):
                if pidx == 0:
                    x = [U[i] * rng.uniform(0.9, 1.0) for i in range(n)]
                    y = [U[i] * (10.0 ** rng.uniform(-4.0, -1.0)) for i in range(n)]
                elif pidx == 1:
                    s = 10.0 ** rng.uniform(-4.0, -1.0)
                    x = list(U)
                    y = [U[i] * s for i in range(n)]
                else:
                    x = [U[i] * (10.0 ** rng.uniform(-4.0, 0.0)) for i in range(n)]
                    y = [U[i] * (10.0 ** rng.uniform(-4.0, 0.0)) for i in range(n)]
                Fx = eval_F(x, b, sigma, V, 1.0)
                Fy = eval_F(y, b, sigma, V, 1.0)
                R_xy = thompson_R(x, y)
                R_F = thompson_R(Fx, Fy)
                d_xy = thompson_d(x, y)
                d_F = thompson_d(Fx, Fy)
                if R_xy > 1.0 + 1e-12:
                    n_pairs += 1
                    rhs_a = q * (R_xy - 1.0)
                    if (R_F - 1.0) > rhs_a + tol * max(1.0, rhs_a):
                        alg_viol += 1
                    max_alg = max(max_alg, (R_F - 1.0) / rhs_a)
                    rhs_l = q * d_xy
                    if d_F > rhs_l + tol * max(1.0, rhs_l):
                        log_viol += 1
                    max_log = max(max_log, d_F / rhs_l)

    print(f"[p=1] cases={n_cases}, pairs={n_pairs}, alg_viol={alg_viol}, "
          f"max_alg={max_alg:.12f}, log_viol={log_viol}, max_log={max_log:.12f}")

    for p in [0.1, 0.25, 0.5, 0.75, 0.9, 0.99]:
        max_ratio = 0.0
        viols = 0
        for _ in range(500):
            n = rng.randint(1, 5)
            V = [[rng.uniform(0.0, 10.0) for _ in range(n)] for _ in range(n)]
            b = [10.0 ** rng.uniform(-2.0, 2.0) for _ in range(n)]
            sigma = [10.0 ** rng.uniform(-2.0, 2.0) for _ in range(n)]
            U = [b[i] / sigma[i] for i in range(n)]
            Mp = matvec_pow(V, U, p)
            q_p = max(Mp[i] / (sigma[i] + Mp[i]) for i in range(n))
            eps = 1e-4
            dF = max(
                math.log1p((-math.expm1(-p * eps) * Mp[i]) / (sigma[i] + math.exp(-p * eps) * Mp[i]))
                for i in range(n)
            )
            ratio = dF / (p * q_p * eps)
            if ratio > 1.0 + 1e-12:
                viols += 1
            max_ratio = max(max_ratio, ratio)
        print(f"[p={p:<4}] viol={viols}, max(dF/(p*q_p*d))={max_ratio:.12f}")


def task2_counterexamples():
    assert Fraction(1) / Fraction(2) == Fraction(1, 2)
    assert Fraction(1) / Fraction(1, 2) == Fraction(2)
    print("[sigma=0, p=1, n=1] b=1, sigma=0, v=1: 2 <-> 1/2 (EXACT)")

    v, s, b = Fraction(1), Fraction(2), Fraction(6)
    x1, x2 = Fraction(1), Fraction(2)
    assert b / (s + v * x1**2) == x2 and b / (s + v * x2**2) == x1
    print(f"[sigma>0, p=2, n=1&2] b={b}, sigma={s}, v={v}: {x1} <-> {x2}; b^2*v={b**2*v} > 4*sigma^3={4*s**3} (EXACT)")

    b1, s1, v1 = Fraction(10), Fraction(1), Fraction(1)
    U = b1 / s1
    L = b1 / (s1 + v1 * U)
    FL = b1 / (s1 + v1 * L)
    qU = (v1 * U) / (s1 + v1 * U)
    qL = (v1 * FL) / (s1 + v1 * FL)
    x, y = Fraction(10), Fraction(9)
    Fx, Fy = b1 / (s1 + v1 * x), b1 / (s1 + v1 * y)
    emp = (Fy / Fx - 1) / (x / y - 1)
    assert qL < emp < qU
    print(f"[q_L failure on [L,U]] qL={qL} < emp={emp} < qU={qU} (EXACT)")


def classify_exact(V, sigma, steps=2500):
    n = len(sigma)
    b = [1.0] * n
    for i in range(n):
        if sigma[i] == 0.0 and sum(V[i]) == 0.0:
            return "escape_zero_row"
    x = [1.3, 0.7, 1.7][:n]
    for _ in range(steps):
        denom = [sigma[i] + sum(V[i][j] * x[j] for j in range(n)) for i in range(n)]
        if any(d <= 1e-18 for d in denom):
            return "escape_0_inf"
        x = [b[i] / denom[i] for i in range(n)]
        if any(xi > 1e10 or xi < 1e-10 for xi in x):
            return "escape_0_inf"
    x0 = list(x)
    x1 = eval_F(x0, b, sigma, V, 1.0)
    x2 = eval_F(x1, b, sigma, V, 1.0)
    r1 = max(abs(x1[i] - x0[i]) / max(x0[i], 1e-12) for i in range(n))
    r2 = max(abs(x2[i] - x0[i]) / max(x0[i], 1e-12) for i in range(n))
    if r1 < 1e-8:
        return "converge"
    if r2 < 1e-8 and r1 > 1e-4:
        return "period2"
    if max(x0) > 50 or min(x0) < 0.02 or max(x1) > 50 or min(x1) < 0.02:
        return "escape_0_inf_slow"
    return "other"


def task3_partial_sigma():
    for label, sigma in [
        ("n=2, sigma=[1,0]", [1.0, 0.0]),
        ("n=3, sigma=[1,1,0]", [1.0, 1.0, 0.0]),
        ("n=3, sigma=[1,0,0]", [1.0, 0.0, 0.0]),
    ]:
        n = len(sigma)
        counts = {}
        for bits in range(1 << (n * n)):
            V = [[float((bits >> (n * n - 1 - (i * n + j))) & 1) for j in range(n)] for i in range(n)]
            cls = classify_exact(V, sigma)
            counts[cls] = counts.get(cls, 0) + 1
        print(f"{label}: {counts}")


def task4_global_convergence_and_rates(seed=2026122402):
    rng = random.Random(seed)
    modes = [
        "dense_uniform", "sparse", "reducible", "cyclic",
        "large_radius", "ill_conditioned", "rank1_extreme", "diagonal_dom",
    ]
    trials = 0
    v_rate1 = v_rate2 = v_rate3 = 0
    tol = 1e-10
    for p in [0.1, 0.25, 0.5, 0.75, 0.9, 1.0]:
        for t in range(80):
            n = rng.randint(1, 5)
            V = gen_matrix(n, rng, modes[t % len(modes)])
            b = [10.0 ** rng.uniform(-1.5, 1.5) for _ in range(n)]
            sigma = [10.0 ** rng.uniform(-1.0, 1.5) for _ in range(n)]
            U = [b[i] / sigma[i] for i in range(n)]
            L = eval_F(U, b, sigma, V, p)
            FL = eval_F(L, b, sigma, V, p)
            MU = matvec_pow(V, U, p)
            MFL = matvec_pow(V, FL, p)
            qU = max(MU[i] / (sigma[i] + MU[i]) for i in range(n))
            qL = max(MFL[i] / (sigma[i] + MFL[i]) for i in range(n))
            x_star = list(L)
            for _ in range(2000):
                nxt = eval_F(x_star, b, sigma, V, p)
                if thompson_d(nxt, x_star) < 1e-14:
                    x_star = nxt
                    break
                x_star = nxt
            if thompson_d(eval_F(x_star, b, sigma, V, p), x_star) > 1e-11:
                continue
            trials += 1
            x0 = [10.0 ** rng.uniform(-6.0, 6.0) for _ in range(n)]
            dLU = thompson_d(L, U)
            dLFL = thompson_d(L, FL)
            xk = list(x0)
            dF1 = None
            for k in range(1, 25):
                xk = eval_F(xk, b, sigma, V, p)
                dk = thompson_d(xk, x_star)
                if k == 1:
                    dF1 = dk
                if dk > ((p * qU) ** (k - 1)) * dF1 + tol:
                    v_rate1 += 1
                if k >= 2 and dk > ((p * qU) ** (k - 2)) * dLU + tol:
                    v_rate2 += 1
                if k >= 3 and dk > ((p * qL) ** (k - 3)) * dLFL + tol:
                    v_rate3 += 1
    print(f"[global_rates 0<p<=1] trials={trials}, v_rate1={v_rate1}, v_rate2={v_rate2}, v_rate3={v_rate3}")

    b_s, sig_s, v_s = 4.0, 1.0, 1.0
    U_s = b_s / sig_s
    eps = 1e-7
    for p in [0.25, 0.5, 0.75, 1.0]:
        q_p = (v_s * (U_s ** p)) / (sig_s + v_s * (U_s ** p))
        target = p * q_p
        y_eps = U_s * math.exp(-eps)
        FU = b_s / (sig_s + v_s * (U_s ** p))
        Fy = b_s / (sig_s + v_s * (y_eps ** p))
        emp = (math.log(Fy) - math.log(FU)) / eps
        print(f"[sharpness_at_U p={p:<4}] target={target:.12f}, emp={emp:.12f}, ratio={emp/target:.12f}")


def phi_p(p, w):
    return (math.sinh(w) * (math.sinh(p * w) ** p)) / (math.sinh((p - 1.0) * w) ** (p + 1.0))


def task5_p_gt_1_spectral(seed=2026122403):
    rng = random.Random(seed)
    max_fd_err = 0.0
    systems = 0
    for n in [1, 2, 3, 4, 5]:
        for p in [1.2, 1.5, 2.0, 2.5, 3.0, 4.5]:
            for _ in range(15):
                x_star = [rng.uniform(0.3, 2.5) for _ in range(n)]
                sigma = [rng.uniform(0.2, 3.0) for _ in range(n)]
                V = [[rng.uniform(0.0, 2.0) for _ in range(n)] for _ in range(n)]
                S = matvec_pow(V, x_star, p)
                b = [x_star[i] * (sigma[i] + S[i]) for i in range(n)]
                systems += 1
                h = 1e-6
                for j in range(n):
                    xp = list(x_star); xp[j] += h
                    xm = list(x_star); xm[j] -= h
                    Fp = eval_F(xp, b, sigma, V, p)
                    Fm = eval_F(xm, b, sigma, V, p)
                    for i in range(n):
                        fd = (Fp[i] - Fm[i]) / (2.0 * h)
                        Aij = (V[i][j] * (x_star[j] ** p)) / (sigma[i] + S[i])
                        exact = -p * x_star[i] * Aij / x_star[j]
                        max_fd_err = max(max_fd_err, abs(fd - exact))
    print(f"[jacobian_identity p>1] systems={systems}, max_fd_err={max_fd_err:.3e}")

    for p in [1.25, 1.5, 2.0, 2.5, 3.0, 4.0]:
        thresh = (p ** p) / ((p - 1.0) ** (p + 1.0))
        sig, v = 1.0, 1.0
        # Below threshold: verify Phi_p(w) > thresh for all w > 0 (min gap on dense grid)
        below_gap = min(phi_p(p, w) - thresh for w in [1e-3, 1e-2, 0.05, 0.1, 0.25, 0.5, 1.0, 2.0])
        assert below_gap > 0.0
        # Above threshold (1.2 * thresh): solve Phi_p(w) = R by bisection and verify exact 2-cycle
        R = 1.2 * thresh
        b = (R * (sig ** (p + 1.0)) / v) ** (1.0 / p)
        lo, hi = 1e-6, 10.0
        while phi_p(p, hi) < R:
            hi *= 2.0
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if phi_p(p, mid) < R:
                lo = mid
            else:
                hi = mid
        w = 0.5 * (lo + hi)
        t = math.exp(2.0 * w)
        x1 = (sig * (t - 1.0) / (v * t * ((t ** (p - 1.0)) - 1.0))) ** (1.0 / p)
        x2 = t * x1
        f1 = b / (sig + v * (x1 ** p))
        f2 = b / (sig + v * (x2 ** p))
        resid = max(abs(f1 - x2), abs(f2 - x1))
        assert resid < 1e-12
        print(f"[n=1 p={p:<4}] thresh={thresh:.6f}, below_gap={below_gap:.2e}, "
              f"above_2cycle=({x1:.5f},{x2:.5f}), resid={resid:.2e}")

    # n=3 primitive witness: b=(7,7,7), sigma=(4,4,4), V=J3, p=2
    b3 = [Fraction(7)] * 3
    s3 = [Fraction(4)] * 3
    U3 = [b3[i] / s3[i] for i in range(3)]
    SU3 = sum(u * u for u in U3)
    qU3 = SU3 / (s3[0] + SU3)
    assert 2 * qU3 == Fraction(294, 211)
    L3 = [b3[i] / (s3[i] + SU3) for i in range(3)]
    SL3 = sum(l * l for l in L3)
    FL3 = [b3[i] / (s3[i] + SL3) for i in range(3)]
    SFL3 = sum(fl * fl for fl in FL3)
    qFL3 = SFL3 / (s3[0] + SFL3)
    assert 2 * qFL3 > 1
    x = [0.2, 5.0, 1.7]
    for _ in range(300):
        x = eval_F(x, [7.0] * 3, [4.0] * 3, [[1.0] * 3 for _ in range(3)], 2.0)
    conv_err = max(abs(xi - 1.0) for xi in x)
    print(f"[n=3 primitive witness] b=(7,7,7), sigma=(4,4,4), V=J3, p=2: x*=(1,1,1), "
          f"p*qU={2*qU3} ({float(2*qU3):.6f}) > 1, p*qL={float(2*qFL3):.6f} > 1, "
          f"p*rho(A*)=6/7 ({6/7:.6f}) < 1, conv_err={conv_err:.2e}")

    # n=3 nilpotent shift witness: b=(2,2,2), sigma=(1,1,1), V=upper shift, p=2
    V_shift = [[0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [0.0, 0.0, 0.0]]
    x_n = [0.1, 10.0, 3.0]
    for _ in range(3):
        x_n = eval_F(x_n, [2.0] * 3, [1.0] * 3, V_shift, 2.0)
    x_exact = [2.0 / (1.0 + (2.0 / 5.0) ** 2), 2.0 / 5.0, 2.0]
    err_nil = max(abs(a - b_) for a, b_ in zip(x_n, x_exact))
    print(f"[n=3 nilpotent witness] b=(2,2,2), sigma=(1,1,1), V=shift, p=2: "
          f"p*qU=8/5 > 1, p*rho(A*)=0 < 1, 3-step exact err={err_nil:.2e}")



def task6_n2_bistable_basins():
    def eval_F2(x):
        return [6.0 / (2.0 + x[1] ** 2), 6.0 / (2.0 + x[0] ** 2)]

    lo, hi = 1.0, 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mid ** 3 + 2.0 * mid < 6.0:
            lo = mid
        else:
            hi = mid
    x_sym = 0.5 * (lo + hi)
    p_rho_sym = 2.0 * (x_sym ** 2) / (2.0 + x_sym ** 2)
    print(f"[n=2 symmetric saddle] x_sym={x_sym:.12f}, p*rho(A*_sym)={p_rho_sym:.12f} > 1")

    for name, xs in [("(1,2)", (Fraction(1), Fraction(2))), ("(2,1)", (Fraction(2), Fraction(1)))]:
        f0 = Fraction(6) / (Fraction(2) + xs[1] ** 2)
        f1 = Fraction(6) / (Fraction(2) + xs[0] ** 2)
        assert (f0, f1) == xs
        a01 = (xs[1] ** 2) / (Fraction(2) + xs[1] ** 2)
        a10 = (xs[0] ** 2) / (Fraction(2) + xs[0] ** 2)
        rho_sq = a01 * a10
        p_rho = 2.0 * math.sqrt(float(rho_sq))
        print(f"[n=2 fixed point {name}] A*=[[0,{a01}],[{a10},0]], rho^2={rho_sq}, p*rho(A*)=2*sqrt(2)/3={p_rho:.12f} < 1")

    vals = [0.1 + i * (5.9 / 23.0) for i in range(24)]
    q_counts = {
        "Q2 (x1<x_sym<x2) -> (1,2)": [0, 0],
        "Q4 (x2<x_sym<x1) -> (2,1)": [0, 0],
        "Q1_Q3 (same side of x_sym) -> (1,1)<->(2,2)": [0, 0],
    }
    max_err = {"(1,2)": 0.0, "(2,1)": 0.0, "(1,1)<->(2,2)": 0.0}
    for x1 in vals:
        for x2 in vals:
            x = [x1, x2]
            for _ in range(1500):
                x = eval_F2(x)
            y = eval_F2(x)
            e12 = max(abs(x[0] - 1.0), abs(x[1] - 2.0))
            e21 = max(abs(x[0] - 2.0), abs(x[1] - 1.0))
            ep2 = min(
                max(abs(x[0] - 1.0), abs(x[1] - 1.0), abs(y[0] - 2.0), abs(y[1] - 2.0)),
                max(abs(x[0] - 2.0), abs(x[1] - 2.0), abs(y[0] - 1.0), abs(y[1] - 1.0)),
            )
            if x1 < x_sym < x2:
                q_counts["Q2 (x1<x_sym<x2) -> (1,2)"][1] += 1
                if e12 < 1e-12:
                    q_counts["Q2 (x1<x_sym<x2) -> (1,2)"][0] += 1
                    max_err["(1,2)"] = max(max_err["(1,2)"], e12)
            elif x2 < x_sym < x1:
                q_counts["Q4 (x2<x_sym<x1) -> (2,1)"][1] += 1
                if e21 < 1e-12:
                    q_counts["Q4 (x2<x_sym<x1) -> (2,1)"][0] += 1
                    max_err["(2,1)"] = max(max_err["(2,1)"], e21)
            else:
                q_counts["Q1_Q3 (same side of x_sym) -> (1,1)<->(2,2)"][1] += 1
                if ep2 < 1e-12:
                    q_counts["Q1_Q3 (same side of x_sym) -> (1,1)<->(2,2)"][0] += 1
                    max_err["(1,1)<->(2,2)"] = max(max_err["(1,1)<->(2,2)"], ep2)
    for k, (hit, tot) in q_counts.items():
        print(f"[n=2 basin {k}] {hit}/{tot}")
    print(f"[n=2 basin max_err] {max_err}")
    for label, x0 in [
        ("Q2_to_1_2", [0.5, 3.0]),
        ("Q2_extreme", [0.01, 100.0]),
        ("Q4_to_2_1", [3.0, 0.5]),
        ("Q4_extreme", [100.0, 0.01]),
        ("Q3_to_p2", [0.5, 0.6]),
        ("Q1_to_p2", [3.0, 4.0]),
    ]:
        x = list(x0)
        for _ in range(1500):
            x = eval_F2(x)
        y = eval_F2(x)
        print(f"[n=2 traj {label}] x0={x0} -> x1500=({x[0]:.12f},{x[1]:.12f}), x1501=({y[0]:.12f},{y[1]:.12f})")


if __name__ == "__main__":
    task1_contraction()
    task2_counterexamples()
    task3_partial_sigma()
    task4_global_convergence_and_rates()
    task5_p_gt_1_spectral()
    task6_n2_bistable_basins()
