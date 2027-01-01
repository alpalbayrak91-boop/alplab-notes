#!/usr/bin/env python3
"""Checks for "A sharp spectral threshold for global convergence of recurrent
divisive normalization".

Part 1 (exact rational arithmetic, standard library only): Example 15.
Part 2 (floating point, needs numpy): random tests of the spectral inequality,
the spectral threshold, its sharpness, and the oscillation bound.
These are consistency tests, not proofs.
"""
from fractions import Fraction as Q
import math


def polymul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, s in enumerate(a):
        for j, t in enumerate(b):
            c[i + j] += s * t
    return c


def polyadd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def exact_example():
    V = ((Q(1, 50), Q(2, 5)), (Q(8), Q(16, 25)))
    b = (Q(23, 8), Q(319, 25))

    def F(x):
        return tuple(b[i] / (1 + sum(V[i][j] * x[j] ** 2 for j in (0, 1))) for i in (0, 1))

    xs = (Q(5, 2), Q(1, 4))
    assert F(xs) == xs
    # eliminant, coefficients from the constant term upwards
    p1 = [575, -200, 0, -4]
    p2 = [575, -75, 0, 996]
    lhs = polyadd(polymul(p1, polymul(p2, p2)), [0, 0, 0, -80 * 1595 ** 2])
    oct_ = [38021875, -7935000, 922875, 90896250, -26569500, -4656300, 111303000, 4960080, 1984032]
    assert lhs == [-c for c in polymul([-5, 2], oct_)]
    # bound the negative terms by AM-GM: 3x^5<=2x^6+x^3, 3x^4<=x^6+2x^3, 3x<=x^3+2
    c = [Q(t) for t in oct_]
    for k, repl in ((5, {6: 2, 3: 1}), (4, {6: 1, 3: 2}), (1, {3: 1, 0: 2})):
        assert c[k] < 0
        for m, w in repl.items():
            c[m] += c[k] * Q(w, 3)
        c[k] = Q(0)
    assert all(t >= 0 for t in c) and c[0] > 0
    # matrix A at the fixed point, up to diagonal similarity
    A = [[V[i][j] * xs[j] ** 2 * xs[i] / b[i] for j in (0, 1)] for i in (0, 1)]
    assert A == [[Q(5, 46), Q(1, 46)], [Q(625, 638), Q(1, 1276)]]
    tr, det = A[0][0] + A[1][1], A[0][0] * A[1][1] - A[0][1] * A[1][0]
    assert (tr, det) == (Q(3213, 29348), Q(-1245, 58696))
    disc = math.sqrt(tr * tr - 4 * det)
    ev = sorted([(float(tr) - disc) / 2, (float(tr) + disc) / 2], key=abs)
    # characteristic polynomial is positive at +-1/2 and det<0: both roots lie in (-1/2,1/2)
    assert Q(1, 4) - tr / 2 + det > 0 and Q(1, 4) + tr / 2 + det > 0 and det < 0
    u, v = (Q(1, 25), Q(1, 15)), (Q(1, 20), Q(1, 10))
    fu, fv = F(F(u)), F(F(v))
    assert all(u[i] < fu[i] <= fv[i] < v[i] for i in (0, 1))
    # contraction of F^2 on the box [u,v]: entrywise bounds on the Jacobians
    def bound(lo, hi):
        top = F(lo)
        return [[2 * top[i] ** 2 * V[i][j] * hi[j] / b[i] for j in (0, 1)] for i in (0, 1)]
    J1, J2 = bound(u, v), bound(F(v), F(u))
    J = [[sum(J2[i][k] * J1[k][j] for k in (0, 1)) for j in (0, 1)] for i in (0, 1)]
    lim = [[Q(73, 1000), Q(12, 1000)], [Q(75, 1000), Q(17, 1000)]]
    assert all(J[i][j] <= lim[i][j] for i in (0, 1) for j in (0, 1))
    print("exact example: all checks passed")
    print("  eigenvalues of A at x*: %.6f, %.6f; spectral radius of the Jacobian: %.6f"
          % (ev[0], ev[1], 2 * abs(ev[1])))
    print("  F^2(u) = (%.6f, %.6f)   F^2(v) = (%.6f, %.6f)" % tuple(map(float, fu + fv)))


def kc(p):
    return p ** p / (p - 1) ** (p + 1)


def Phi(p, w):
    return math.sinh(w) * math.sinh(p * w) ** p / math.sinh((p - 1) * w) ** (p + 1)


def ratio(p, k):
    """R_p(kappa) by bisection."""
    if k <= kc(p):
        return 1.0
    lo, hi = 0.0, 1.0
    while Phi(p, hi) < k:
        hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        if mid > 0 and Phi(p, mid) < k:
            lo = mid
        else:
            hi = mid
    return math.exp(2 * hi)


def random_tests():
    import numpy as np
    rng = np.random.default_rng(20261226)
    rho = lambda M: max(abs(np.linalg.eigvals(M)))

    def extremes(W, p, tol=1e-13, cap=20000):
        up = np.ones(len(W))
        for _ in range(cap):
            lo = 1 / (1 + W @ up ** p)
            new = 1 / (1 + W @ lo ** p)
            if abs(new - up).max() < tol:
                return lo, new
            up = new
        return lo, up

    # spectral inequality, tested at prescribed fixed points
    worst, count = math.inf, 0
    for _ in range(20000):
        p = rng.uniform(0.2, 12)
        n = int(rng.integers(1, 6))
        z = rng.uniform(0.02, 0.98, n)
        M = np.exp(rng.normal(0, 2, (n, n))) * (rng.random((n, n)) < rng.choice([0.4, 0.7, 1.0]))
        s = M.sum(1)
        z = np.where(s > 0, z, 1.0)
        A = M / np.where(s > 0, s, 1)[:, None] * (1 - z)[:, None]
        r = rho(A)
        if r < 1e-6:
            continue
        W = A / (z[:, None] * z[None, :] ** p)
        worst = min(worst, math.log(rho(W)) - math.log(r) + (p + 1) * math.log(1 - r))
        count += 1
    assert worst > -1e-9
    print("spectral inequality: %d cases, smallest log(rho(W)) - log(r/(1-r)^(p+1)) = %.1e" % (count, worst))

    conv = cyc = osc = 0
    for p in (1.2, 1.5, 2.0, 3.0, 6.0, 15.0):
        for _ in range(100):
            n = int(rng.integers(1, 7))
            W = np.exp(rng.normal(0, rng.choice([0.3, 2.0]), (n, n))) * (rng.random((n, n)) < 0.7)
            r = rho(W)
            if r < 1e-6:
                continue
            lo, up = extremes(W * 0.97 * kc(p) / r, p)
            assert np.log(up / lo).max() < 1e-6, (p, W)
            conv += 1
            s = W.sum(1)
            if s.min() > 0:
                k = kc(p) * rng.uniform(1.05, 3)
                lo, up = extremes(W / s[:, None] * k, p)
                assert abs(np.log(up / lo) - math.log(ratio(p, k))).max() < 1e-6
                cyc += 1
            k = kc(p) * rng.uniform(1.05, 5)
            lo, up = extremes(W * k / s.max(), p)
            assert np.log(up / lo).max() <= math.log(ratio(p, k)) + 1e-9
            osc += 1
    print("rho(W) = 0.97 kappa_c: %d random matrices, all converge" % conv)
    print("equal row sums kappa > kappa_c: %d matrices, all have a 2-cycle of ratio R_p(kappa)" % cyc)
    print("largest row sum kappa > kappa_c: %d matrices, ratio never above R_p(kappa)" % osc)


if __name__ == "__main__":
    exact_example()
    try:
        import numpy  # noqa: F401
    except ImportError:
        print("numpy not found: random tests skipped")
    else:
        random_tests()
