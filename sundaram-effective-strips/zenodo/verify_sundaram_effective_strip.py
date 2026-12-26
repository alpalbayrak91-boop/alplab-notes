#!/usr/bin/env python3
"""
Reproducible verification suite (Sections 4-6) for:
  Sundaram's Conjecture — Effective Long-Column Strips, Unconditional Hook Strip,
  and Reduction of T_4 Positivity to a Single Partition-Inequality Block (v1.0.2).

Blocks [1]-[5] and the hook coefficient check in [6] use exact integer arithmetic;
the numerical constants Q_odd(phi^-1) and phi_4^4 in [6] use standard IEEE-754 floats.
Zero external dependencies (Python 3 standard library only).
"""

from functools import lru_cache
import math


def beta_series(k: int, max_n: int) -> list[int]:
    """
    Compute beta_k(n) = [q^n] prod_{m=1}^{k} 1 / (1 - (-1)^{m-1} q^m)
    for 0 <= n <= max_n using exact integer arithmetic.
    """
    coeffs = [0] * (max_n + 1)
    coeffs[0] = 1
    for m in range(1, k + 1):
        sign = 1 if (m % 2 == 1) else -1
        for n in range(m, max_n + 1):
            coeffs[n] += sign * coeffs[n - m]
    return coeffs


def d_series(k: int, max_n: int) -> list[int]:
    """d_k(M) = beta_k(M-4) + beta_k(M-1) - beta_k(M)."""
    b = beta_series(k, max_n)
    out = [0] * (max_n + 1)
    for m in range(max_n + 1):
        v = -b[m]
        if m >= 1:
            v += b[m - 1]
        if m >= 4:
            v += b[m - 4]
        out[m] = v
    return out


def F_T4_series(k: int, max_n: int) -> list[int]:
    """F_{T4}(k, m) = sum_{j=0}^{m-4} beta_k(j) - beta_k(m)."""
    b = beta_series(k, max_n)
    pref = [0] * (max_n + 1)
    s = 0
    for i in range(max_n + 1):
        s += b[i]
        pref[i] = s
    out = [0] * (max_n + 1)
    for m in range(max_n + 1):
        out[m] = (pref[m - 4] if m >= 4 else 0) - b[m]
    return out


def verify_t4_dp(max_m: int = 35):
    """Exact DP verification of T_4(m, tau) >= 0 for 5 <= m <= max_m."""
    F_cache = {k: F_T4_series(k, max_m) for k in range(1, max_m)}

    @lru_cache(maxsize=None)
    def min_T4(m: int, max_part: int) -> int:
        if m == 0:
            return 0
        best = (m - 4) if m >= 4 else -1
        upper = min(m, max_part)
        for a in range(2, upper + 1):
            k = a - 1
            r = m - a
            if k % 2 == 0:
                val = F_cache[k][m] + min_T4(r, a)
            else:
                val = F_cache[k][m] - max_T4(r, a)
            if val < best:
                best = val
        return best

    @lru_cache(maxsize=None)
    def max_T4(m: int, max_part: int) -> int:
        if m == 0:
            return 0
        best = (m - 4) if m >= 4 else -1
        upper = min(m, max_part)
        for a in range(2, upper + 1):
            k = a - 1
            r = m - a
            if k % 2 == 0:
                val = F_cache[k][m] + max_T4(r, a)
            else:
                val = F_cache[k][m] - min_T4(r, a)
            if val > best:
                best = val
        return best

    fails = 0
    mins = {}
    for m in range(5, max_m + 1):
        v = min_T4(m, m)
        mins[m] = v
        if v < 0:
            fails += 1
    return fails, mins[5], mins[6], mins[7], mins[10], mins[max_m]


def verify_theorem91_polynomial_and_finite_d(j_min: int = 18, j_max: int = 22, m_max: int = 35):
    """
    Verify two computational ingredients of Theorem 9.1 (does not encode the 11-branch
    injection Phi_1 itself):
      1. Exact polynomial expansion of P(q) = (q^4+q-1) prod_{u in {1,3,5,7,9}} (1+q^u)
      2. Exact nonnegativity of d_j(M) for finite j in [j_min, j_max], M in [4, m_max]
    """
    poly = [0] * 30
    poly[0] = -1
    poly[1] = 1
    poly[4] = 1
    for u in (1, 3, 5, 7, 9):
        nxt = [0] * (len(poly) + u)
        for deg, c in enumerate(poly):
            if c:
                nxt[deg] += c
                nxt[deg + u] += c
        poly = nxt
    neg_terms = {deg: c for deg, c in enumerate(poly) if c < 0}
    assert neg_terms == {0: -1, 3: -1}, f"Unexpected negative terms in P(q): {neg_terms}"

    checked = 0
    min_d = 10**18
    for j in range(j_min, j_max + 1):
        dj = d_series(j, m_max)
        for m in range(4, m_max + 1):
            checked += 1
            if dj[m] < min_d:
                min_d = dj[m]
            assert dj[m] >= 0, f"d_{j}({m}) = {dj[m]} < 0"
    return neg_terms, checked, min_d


def verify_k_le_17_base_cases(max_n: int = 3700):
    """
    Verify Corollary 9.4 finite base cases up to max_n:
      - F_{T4}(k, m) >= 0 for all k in [1, 17], m in [5, max_n]
      - Even k in {6,8,10,12,14,16}: d_k(M) >= 0 for M >= 16 up to max_n
        (M starts at 16 because d_6(8) = d_6(11) = d_10(15) = -1)
      - 45/45 (C) pairs (odd k <= 17, even 2 <= b <= k+1): F_{T4}(k, N) >= F_{T4}(b-1, N-k-1)
      - 36/36 (D) pairs (odd k <= 17, odd 3 <= b <= k): A(k,b,N) := F_{T4}(k,N) - F_{T4}(k,N-b) >= F_{T4}(b-1, N-k-1)
    """
    F_cache = {k: F_T4_series(k, max_n) for k in range(1, 18)}
    d_cache = {k: d_series(k, max_n) for k in range(6, 17, 2)}

    # Confirm the three exact negative values below M=16 for even k in {6..16}
    assert d_cache[6][8] == -1 and d_cache[6][11] == -1 and d_cache[10][15] == -1

    f_base_fails = 0
    for k in range(1, 18):
        for m in range(5, max_n + 1):
            if F_cache[k][m] < 0:
                f_base_fails += 1

    even_fails = 0
    for k in range(6, 17, 2):
        for m in range(16, max_n + 1):
            if d_cache[k][m] < 0:
                even_fails += 1

    c_pairs = 0
    c_fails = 0
    for k in range(1, 18, 2):
        for b in range(2, k + 2, 2):
            c_pairs += 1
            for N in range(k + 1 + b, max_n + 1):
                val = F_cache[k][N] - F_cache[b - 1][N - k - 1]
                if val < 0:
                    c_fails += 1

    d_pairs = 0
    d_fails = 0
    for k in range(3, 18, 2):
        for b in range(3, k + 1, 2):
            d_pairs += 1
            for N in range(k + 1 + b, max_n + 1):
                val = (F_cache[k][N] - F_cache[k][N - b]) - F_cache[b - 1][N - k - 1]
                if val < 0:
                    d_fails += 1

    return f_base_fails, even_fails, c_pairs, c_fails, d_pairs, d_fails


def verify_open_block_margins():
    """Verify boundary margins for the single remaining open block (D-Interior) (k=19, 21, 25)."""
    results = {}
    for k in (19, 21, 25):
        max_n = 3 * k + 10
        Fk = F_T4_series(k, max_n)
        min_lt = (10**18, None)
        min_ge = (10**18, None)
        for b in range(3, k - 1, 2):
            Fbm1 = F_T4_series(b - 1, max_n)
            for N in range(k + 1 + b, max_n + 1):
                val = (Fk[N] - Fk[N - b]) - Fbm1[N - k - 1]
                if N < 2 * k:
                    if val < min_lt[0]:
                        min_lt = (val, (k, b, N))
                else:
                    if val < min_ge[0]:
                        min_ge = (val, (k, b, N))
        results[k] = (min_lt, min_ge)
    return results


def verify_kernel_and_layer_obstructions():
    """
    Verify two exact Section 6 obstructions:
      1. Negative coefficients [q^b], [q^{b+1}], [q^{k-1}] = -1 in K(k,b;q) for (13,7) and (19,3)
      2. Single-layer monotonicity failures d_18(23) < d_18(19) and d_22(27) < d_22(23)
    """
    kernel_out = {}
    for k, b in ((13, 7), (19, 3)):
        deg = k + 2
        inv = [0] * (deg + 1)
        inv[0] = 1
        for i in range(k - 1, deg + 1):
            inv[i] -= inv[i - (k - 1)]
        for i in range(k, deg + 1):
            inv[i] += inv[i - k]
        diff = inv[:]
        diff[2] -= 1
        K = [0] * (deg + 1)
        for i in range(deg + 1):
            s = 0
            for t in range(b):
                if i - t >= 0:
                    s += diff[i - t]
            K[i] = s
        kernel_out[(k, b)] = (K[b], K[b + 1], K[k - 1])

    d18 = d_series(18, 25)
    d22 = d_series(22, 30)
    layer_out = {
        (18, 23, 19): (d18[23], d18[19]),
        (22, 27, 23): (d22[27], d22[23]),
    }
    return kernel_out, layer_out


def verify_section4_hook_coeffs_and_constants(max_k: int = 12):
    """
    Verify Section 4 Theorem 8C hook identity and constants:
      1. Exact integer check of c_s((1^kappa)) = (-1)^{kappa-s} q_odd(s) for 1 <= kappa <= max_k, 0 <= s < kappa,
         where q_odd(s) = [t^s] prod_{j>=1} 1/(1 - t^{2j-1}) = [t^s] prod_{m>=1} (1 + t^m) (odd parts, repetitions allowed).
      2. Numerical verification of Q_odd(phi^-1) = 3.985388857... and phi_4^4 = 3.629658...
    """
    q_odd = [0] * (max_k + 1)
    q_odd[0] = 1
    for odd in range(1, max_k + 1, 2):
        for s in range(odd, max_k + 1):
            q_odd[s] += q_odd[s - odd]

    # Bivariate expansion of prod_{j>=1} 1 / (1 - v_j(t) z^j)
    P = [[0] * (max_k + 1) for _ in range(max_k + 1)]
    P[0][0] = 1
    for j in range(1, max_k + 1):
        sign = 1 if (j % 2 == 1) else -1
        vj = [0] * (max_k + 1)
        m = 1
        while j * m <= max_k:
            vj[j * m] = sign ** (m - 1)
            m += 1
        newP = [row[:] for row in P]
        cur = [1] + [0] * max_k
        for c in range(1, max_k // j + 1):
            cur = [sum(cur[a] * vj[s - a] for a in range(s + 1)) for s in range(max_k + 1)]
            for k in range(max_k - j * c + 1):
                for s in range(max_k + 1):
                    if P[k][s]:
                        for b in range(j * c, max_k - s + 1):
                            newP[k + j * c][s + b] += P[k][s] * cur[b]
        P = newP

    checked_pairs = 0
    for kappa in range(1, max_k + 1):
        for s in range(kappa):
            cs = sum(((-1) ** r) * P[kappa - r][s] for r in range(kappa + 1))
            assert cs == ((-1) ** (kappa - s)) * q_odd[s], (
                f"Mismatch at kappa={kappa}, s={s}: {cs} != {((-1) ** (kappa - s)) * q_odd[s]}"
            )
            checked_pairs += 1

    inv_phi = 2.0 / (1.0 + math.sqrt(5.0))
    q_val = 1.0
    for j in range(1, 200):
        q_val /= (1.0 - inv_phi ** (2 * j - 1))
    assert abs(q_val - 3.985388857) < 1e-6

    # Unique real root > 1 of x^4 - x^3 - 1 = 0 via bisection
    lo, hi = 1.0, 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mid**4 - mid**3 - 1.0 < 0.0:
            lo = mid
        else:
            hi = mid
    phi4_pow4 = (0.5 * (lo + hi)) ** 4
    assert abs(phi4_pow4 - 3.629658) < 1e-5

    return q_odd[:8], checked_pairs, round(q_val, 4), round(phi4_pow4, 4)


def main():
    print("=== Sundaram Conjecture Effective-Strip Verification Suite (v1.0.2) ===")
    fails_t4, m5, m6, m7, m10, m35 = verify_t4_dp(35)
    print(f"[1] T_4(m, tau) >= 0 exact DP (5 <= m <= 35): fails={fails_t4}, min(5,6,7,10,35)=({m5},{m6},{m7},{m10},{m35})")
    assert fails_t4 == 0

    neg_terms, checked_d, min_d = verify_theorem91_polynomial_and_finite_d(18, 22, 35)
    print(f"[2] Theorem 9.1 P(q) negative terms: {neg_terms}; finite d_j(M) >= 0 (j=18..22, M=4..35): checked={checked_d}, min={min_d}")

    f_base_fails, even_fails, c_pairs, c_fails, d_pairs, d_fails = verify_k_le_17_base_cases(3700)
    print(
        f"[3] Corollary 9.4 (N <= 3700): F_T4(k<=17, m=5..3700) fails={f_base_fails}, "
        f"even_k d_k(M>=16) fails={even_fails}, (C) {c_pairs} pairs fails={c_fails}, (D) {d_pairs} pairs fails={d_fails}"
    )
    assert f_base_fails == 0 and even_fails == 0 and c_fails == 0 and d_fails == 0

    margins = verify_open_block_margins()
    for k, (mlt, mge) in margins.items():
        print(f"[4] Open block (D-Interior) k={k}: min(N<2k)=+{mlt[0]} at {mlt[1]}, min(N>=2k)=+{mge[0]} at {mge[1]}")

    kobs, lobs = verify_kernel_and_layer_obstructions()
    for (k, b), (cb, cb1, ckm1) in kobs.items():
        print(f"[5] Kernel K({k},{b};q) obstruction: [q^{b}]={cb}, [q^{b+1}]={cb1}, [q^{k-1}]={ckm1}")
        assert (cb, cb1, ckm1) == (-1, -1, -1)
    for (j, m_hi, m_lo), (v_hi, v_lo) in lobs.items():
        print(f"[5] Single-layer d_{j}({m_hi})={v_hi} < {v_lo}=d_{j}({m_lo}) (s=4 obstruction)")
        assert v_hi < v_lo

    q_prefix, hook_pairs, q_val, phi4_pow4 = verify_section4_hook_coeffs_and_constants(12)
    print(
        f"[6] Section 4 hook identity (kappa<=12, {hook_pairs} pairs): q_odd[:8]={q_prefix}, "
        f"Q_odd(phi^-1)={q_val}, phi_4^4={phi4_pow4}"
    )

    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
