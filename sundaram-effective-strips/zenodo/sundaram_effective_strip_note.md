# Effective Long-Column Strips for Sundaram's Conjecture: Unconditional Hook Strip, $\kappa \le 4$ Closure, and Exact Reduction of $T_4$ Positivity

- **Author:** Alp Albayrak (Independent Researcher, Istanbul, Türkiye · ORCID: `0009-0008-9737-4477`)
- **Date:** 2026-12-25 · **Version:** 1.0.2
- **License:** CC BY 4.0

---

## 1. Problem Statement, Context, and Scope of This Archive

For $n \ge 1$, order the integer partitions of $n$ in reverse-lexicographic order $(1^n) < (2, 1^{n-2}) < \dots < (n)$. For $\lambda, \mu \vdash n$, define the unweighted partial row sum of the character table of $S_n$:
$$S_\lambda(\mu) := \sum_{\nu \le \mu} \chi^\lambda(\nu)$$
(with the empty-partition convention $S_\emptyset(\emptyset) := 1$ for $n = 0$).

**Sundaram's Conjecture** (Sheila Sundaram, 2018/2019, `arXiv:1808.01416`, *Electron. J. Combin.* 26(1) #P1.1, Conjecture 1) asserts that $S_\lambda(\mu) \ge 0$ for all $n \ge 1$ and all $\lambda, \mu \vdash n$.

On December 17, 2026, Lijie Yang (`arXiv:2612.28218v1`, *An Asymptotic Form of Sundaram's Conjecture*) proved the conjecture for all sufficiently large $n \ge N_0$ (with ineffective $N_0$), verified $n \le 40$, and closed $\kappa(\lambda) := n - \max(\lambda_1, \ell(\lambda)) \le 1$ unconditionally for all $n \ge 5$. In Yang's decomposition, the long-column strip $\lambda = (n - \kappa, \alpha)'$ ($\alpha \vdash \kappa$, $\kappa \ge 2$) remained purely asymptotic with no effective threshold.

This document is a **research summary note and partial verification archive** (full proofs of Theorems 1–8D and the multi-branch combinatorial injections appear in the companion manuscript). It records:
1. **Machine-checked Lean 4 core** (`sundaram_revlex_mono.lean`) of the universal reverse-lexicographic insertion monotonicity underlying the $T_\rho^-$ reduction.
2. **Summary of unconditional effective results:** complete closure of $\kappa = 2, 3, 4$ (10 infinite families) for all $n \ge 1$; an Effective Fixed-$\kappa$ Long-Column Theorem (Theorem 6); universal SYT descent/subshape bounds (Theorems 8A–8B); and an unconditional effective strip $\kappa \le \frac{1}{2}\ln n$ (for $n \ge C_0 \kappa^2 2^{7\kappa/4}$ with an explicit computable constant $C_0 > 0$) for the hook family $\alpha = (1^\kappa)$ (Theorem 8C).
3. **Exact reduction of the general-$\alpha$ effective strip (Theorem 8D):** reduction of the $T_4$ positivity conjecture ($T_4(m, \tau) \ge 0$ for $m \ge 5$) to four pure-$\beta_k$ inequalities (A)–(D), with unconditional proofs of (A), (B), (C) for all $k \ge 1$, plus (D) for $k \le 17$ and boundary $b = k$ for all odd $k \ge 19$, supported by exact integer verification of the Section 4–6 computational blocks in `verify_sundaram_effective_strip.py`. Only the single interior block of (D) (odd $k \ge 19$, odd $b \in [3, k - 2]$, $N \ge k + 1 + b$) remains open; its exact local-kernel and shifted-injection obstructions are documented in Section 6.

---

## 2. Universal $T_\rho^-$ Reduction Identity (Formalized in Lean 4)

For any partition $\nu \vdash n$, let $m_j(\nu)$ denote the multiplicity of part $j$ in $\nu$ and $\ell(\nu) = \sum_{j \ge 1} m_j(\nu)$ its length. Given a finite multiset of positive parts $\rho$ with multiplicity vector $\mathbf{c} = (c_1, c_2, \dots)$ (so $c_j = m_j(\rho)$), define the signed partial multiplicity sum
$$T_\rho^-(\mu) := \sum_{\nu \le \mu} (-1)^{n - \ell(\nu)} \left(\prod_{j : c_j \ge 1} \binom{m_j(\nu)}{c_j}\right).$$
For any integer multiplicity vector $\mathbf{s} = (s_1, s_2, \dots)$ supported on $\rho$ (meaning $s_j \ge c_j$ whenever $c_j \ge 1$, and $s_j = 0$ whenever $c_j = 0$), let $W(\mathbf{s}) := \sum_{j \ge 1} j s_j$ be its total weight, and let $\mu^{(-\mathbf{s})} \vdash (n - W(\mathbf{s}))$ denote the largest partition in reverse-lexicographic order such that inserting $s_j$ copies of each part $j$ into $\mu^{(-\mathbf{s})}$ yields a partition $\le \mu$ (taking $S_{(1^{n - W(\mathbf{s})})}(\mu^{(-\mathbf{s})}) := 0$ if no such partition exists, and $S_\emptyset(\emptyset) := 1$ when $W(\mathbf{s}) = n$ and the multiset $\mathbf{s}$ itself forms a partition $\le \mu$).

In `sundaram_revlex_mono.lean` (Pure Lean 4 Core, 0 Mathlib imports, 0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only), we prove:
- `weakDec_insertDesc`: inserting a part preserves weakly decreasing order.
- `revlex_insert_strict_mono` & `revlex_insertMulti_strict_mono`: inserting any positive-part list $\rho$ preserves strict reverse-lexicographic order on equal-weight partitions.
- `partSum_sub_length_insertDesc`: sign-parity shift $(-1)^{c-1}$ under insertion of part $c$.
- `hockey_stick`: $\sum_{i=0}^{m-1} \binom{i}{r} = \binom{m}{r+1}$.

Consequently, for any multiplicity vector $\mathbf{c}$ of $\rho$:
$$T_\rho^-(\mu) = \sum_{\substack{s_j \ge c_j \; (c_j \ge 1),\; s_j = 0 \; (c_j = 0) \\ W(\mathbf{s}) \le n}} (-1)^{\sum_j (j-1) s_j} \left(\prod_{j : c_j \ge 1} \binom{s_j - 1}{c_j - 1}\right) S_{(1^{n - W(\mathbf{s})})}\!\left(\mu^{(-\mathbf{s})}\right).$$

---

## 3. Summary of Unconditional Closure of $\kappa = 2, 3, 4$ and Effective Fixed-$\kappa$ Theorem

For $\mu \vdash n$ and $s \in \{0, \dots, n\}$, define the single-column partial sums $x_s(\mu) := S_{(1^{n-s})}(\mu^{(-1^s)}) \ge 0$ (where $(1^s)$ denotes the multiplicity vector with $s$ copies of part 1) and the alternating partition numbers
$$\beta_k(n) := [q^n] B_k(q), \qquad B_k(q) := \prod_{m=1}^{k} \frac{1}{1 - (-1)^{m-1} q^m}.$$
For $\kappa = 2$, let $y_t(\mu) := S_{(1^{n-2t})}(\mu^{(-2^t)})$ and define the 2-block discrepancy $\Delta^{(2)}(\mu) := \sum_{t=1}^{\lfloor n/2 \rfloor} (-1)^t (x_{2t}(\mu) - y_t(\mu))$ so that $T_{(2)}^-(\mu) = \sum_{t=1}^{\lfloor n/2 \rfloor} (-1)^t x_{2t}(\mu) - \Delta^{(2)}(\mu)$. Analogously, $\Delta^{(3)}(\mu)$ denotes the 3-block discrepancy between $T_{(3)}^-(\mu)$ and its $x_s$-projection in the Jacobi–Trudi expansion for $\kappa = 3$.

- **Theorem 1 ($\lambda = (3, 1^{n-3})$, unconditional $\forall n \ge 1$):** Using the 2-block alternating bound $|\Delta^{(2)}(\mu)| \le \lfloor n/2 \rfloor$, $S_{(3,1^{n-3})}(\mu) \ge \lceil 3n/2 \rceil - 6 \ge 3 > 0$ for all $n \ge 6$ (with $n \in \{3, 4, 5\}$ verified directly).
- **Lemma 3.4-T (unconditional $\forall k \ge 18, n \ge 4$):** $\beta_k(n) \le \beta_k(n-2) + \beta_k(n-3)$ via an explicit 9-branch combinatorial injection. Combined with a 4-branch Region I injection and 112 exact integer cyclotomic certificates ($M \le 6196$), this proves **Theorem 2-T**: $T(n, \mu) := \sum_{s=2}^n x_s(\mu) - x_0(\mu) \ge 0$ for all $n \ge 2, \mu \vdash n$.
- **Theorem 2 ($\lambda = (2, 2, 1^{n-4})$, unconditional $\forall n \ge 1$):** $S_{(2,2,1^{n-4})}(\mu) \ge \lceil 3n/2 \rceil - 10 \ge 2 > 0$ for all $n \ge 8$ ($n \in \{4, 5, 6, 7\}$ verified directly), closing the entire $\kappa = 2$ strip.
- **Theorems 3–5 ($\kappa = 3$, unconditional $\forall n \ge 1$):** Using the sharp 3-block bound $|\Delta^{(3)}(\mu)| \le n^2/72 + n$ and Theorem 2-T, all three $\kappa = 3$ families $(3,2,1^{n-5})$ ($n \ge 7$), $(4,1^{n-4})$ ($n \ge 10$), and $(2,2,2,1^{n-6})$ ($n \ge 10$) are closed unconditionally for all $n \ge 1$.
- **Theorem 6 (Effective Fixed-$\kappa$ Long-Column Theorem) & $\kappa = 4$ Closure:** Expanding the Jacobi–Trudi determinant along its first row yields $S_{(n-\kappa,\alpha)'}(\mu) = \sum_{s=0}^n c_s(\alpha) x_s(\mu) - E_\alpha(n, \mu)$ with $n$-independent generating function $G_\alpha(t) = \sum_{s \ge 0} c_s(\alpha) t^s$ and graded error $E_\alpha(n, \mu) = O_\alpha(n^{\kappa-2})$. Whenever greedy Theorem 2-T transport terminates at finite $K(\alpha)$, $S_{(n-\kappa,\alpha)'}(\mu) \ge C_\alpha n^{\kappa-1} - R_\alpha(n) > 0$ with $C_\alpha \ge \frac{53}{36} \frac{f^\alpha}{(\kappa-1)!}$ (where $f^\alpha$ is the number of standard Young tableaux of shape $\alpha$). All five $\kappa = 4$ families are closed unconditionally for all $n \ge 1$ (cubic thresholds $N_0 \in \{8, 9, 9, 15, 16\}$ plus exact check $n \le 17$).

---

## 4. Universal SYT Bounds and Unconditional Hook Strip $\kappa \le \frac{1}{2}\ln n$

Let $\varphi := (1 + \sqrt{5})/2 \approx 1.618034$ be the golden ratio, let $q_{\text{odd}}(s)$ be the number of partitions of $s$ into odd parts (repetitions allowed; equivalently, into distinct parts by Euler's partition identity) with generating function
$$Q_{\text{odd}}(t) := \sum_{s \ge 0} q_{\text{odd}}(s) t^s = \prod_{j \ge 1} \frac{1}{1 - t^{2j-1}} = \prod_{m \ge 1} (1 + t^m),$$
and let $\varphi_4 \approx 1.380278$ be the unique real root $> 1$ of $x^4 - x^3 - 1 = 0$ (so $\varphi_4^4 \approx 3.6297$).

- **Dominance monotonicity refutation:** For $\kappa = 4$, $(2,2) \triangleright (2,1,1)$ yet $G_{(2,2)}(\varphi^{-1})/f^{(2,2)} = 4.046149 > 3.848271 = G_{(2,1,1)}(\varphi^{-1})/f^{(2,1,1)}$; similarly $K(\alpha) \le 2\kappa - 1$ breaks at $\kappa = 11$ ($K((11)) = 22$).
- **Theorem 8A (Unconditional, all $\kappa \ge 1, \alpha \vdash \kappa$):** Via a universal SYT descent and subshape bijection, $G_\alpha(\varphi^{-1}) \ge 0.135956\, f^\alpha \varphi^\kappa > 0$.
- **Theorem 8B (Unconditional, all $\kappa \ge 2, \alpha \vdash \kappa$):** $c_s(\alpha) \ge 0.01279\, f^\alpha \binom{s-1}{\kappa-1} > 0$ for all $s \ge \lceil 3.5\kappa \rceil$.
- **Theorem 8C (Unconditional Hook Strip):** For $\alpha = (1^\kappa)$, $c_s((1^\kappa)) = (-1)^{\kappa-s} q_{\text{odd}}(s)$ for $s \in [0, \kappa - 1]$ (verified for $\kappa \le 12$ in `verify_sundaram_effective_strip.py`), giving $\sum_{s=0}^{\kappa-1} c_s^-((1^\kappa)) \varphi^{-s} \le Q_{\text{odd}}(\varphi^{-1}) \approx 3.9854$ (where $c_s^- := \max(0, -c_s)$). Combining the Fibonacci upper bound with Theorem 8B unconditionally establishes Sundaram's Conjecture for all hooks $\lambda = (\kappa + 1, 1^{n - \kappa - 1})$ on the effective strip $\kappa \le \frac{1}{2}\ln n$ for $n \ge C_0 \kappa^2 2^{7\kappa/4}$ (with an explicit computable constant $C_0 > 0$ derived in the companion manuscript, free of ineffective Roichman/smoothing constants).
- **Theorem 8D ($T_4$-Conditional General-$\alpha$ Strip):** Conditional on $T_4(m, \tau) \ge 0$ for all $m \ge 5, \tau \vdash m$, the saddle exponent $c_4 = \varphi_4^4 \approx 3.6297 > 3.5$ closes finite transport for every $\alpha \vdash \kappa$, yielding the effective strip $\kappa \le \frac{1}{2}\ln n$ for $n \ge C_1 \kappa^2 p(\kappa) 2^{7\kappa/4}$ (with an explicit computable constant $C_1 > 0$ derived in the companion manuscript, free of ineffective constants).

---

## 5. Exact Reduction of $T_4(m, \tau) \ge 0$: Unconditional (A)–(C) and $k \le 17$ Base

For $m \ge 1$ and $\tau \vdash m$, define the shifted-tail functional
$$T_4(m, \tau) := \sum_{s=4}^{m} x_s(\tau) - x_0(\tau),$$
with $T_4(0, \emptyset) := 0$. On the all-ones partition $\tau = (1^m)$, $x_s((1^m)) = 1$ for $s \in [0, m]$, so $T_4(m, (1^m)) = m - 4$ for $m \ge 4$ and $T_4(m, (1^m)) = -1$ for $m \in \{1, 2, 3\}$. For any partition with largest part $a \ge 2$, setting $k = a - 1$ and $r = m - a \ge 0$, single-block decomposition gives
$$T_4(m, (a, \sigma)) = F_{T_4}(k, m) + (-1)^k T_4(r, \sigma), \qquad F_{T_4}(k, m) := \sum_{j=0}^{m-4} \beta_k(j) - \beta_k(m).$$
Exact DP verification confirms $T_4(m, \tau) \ge 0$ with 0 counterexamples for $m \in [5, 50]$ (reproduced through $m \le 35$ in `verify_sundaram_effective_strip.py`; only five negative values occur at $m \le 4$, all equal to $-1$). A linear reduction from Theorem 2-T + Yang Theorem 1.2 to $T_4 \ge 0$ is impossible (explicit Farkas witness $x = (6t, 2, 2t, 2t, 0, \dots, 0, t, t) \implies T_4 = -4t \to -\infty$).

Simultaneous induction $P(m)$ ($m \ge 5$): **(L$_m$)** $T_4(m, \tau) \ge 0$ and **(U$_m$)** $T_4(m, \tau) \le F_{T_4}(k, m + k + 1)$ ($\forall$ odd $k \ge 1, \tau_1 \le k + 1$) reduces $T_4 \ge 0$ to four pure-$\beta_k$ inequalities:

- **(A) Base positivity** ($F_{T_4}(k, m) \ge 0$, $k \ge 1, m \ge 5$): **PROVED UNCONDITIONALLY** ($k \le 5$ algebraic; $k = 6..17$ via Lemma 9.3 + exact verification up to $N \le 3700$; $k \ge 18$ via Lemma 3.4-T).
- **(B) All-ones base:** **PROVED UNCONDITIONALLY** for all odd $k \ge 1, m \ge 5$.
- **(C) Even-$b$ step** ($F_{T_4}(k, N) \ge F_{T_4}(b-1, N-k-1)$, odd $k \ge 1$, even $b \in [2, k+1]$, $N \ge k+1+b$): **PROVED UNCONDITIONALLY FOR ALL $k \ge 1$**:
  - **Theorem 9.1 ($j \ge 18, M \ge 4$):** $d_j(M) := \beta_j(M-4) + \beta_j(M-1) - \beta_j(M) \ge 0$ via an explicit 11-branch injection $\Phi_1$ grounded in $P(q) = (q^4+q-1)\prod_{u \in \{1,3,5,7,9\}}(1+q^u) = -1 - q^3 + R(q)$ ($R(q)$ having nonnegative coefficients; the polynomial identity and finite $d_j(M)$ for $j \in [18,22], M \in [4,35]$ are checked in `verify_sundaram_effective_strip.py`).
  - **Corollary 9.2 ($k \ge 19$):** Exact identity $F_{T_4}(k,N) - F_{T_4}(k-2,N-2) = d_{k-1}(N) + d_{k-1}(N-1) + d_{k-1}(N-k) + F_{T_4}(k,N-2k)$ reduces all odd $k \ge 19$ to $k = 17$.
  - **Lemma 9.3 (5-line Elementary Riemann-Sum Envelope) & Corollary 9.4 ($k \le 17$):** For any positive integer weight tuple $D = [w_1, \dots, w_r]$ ($r \ge 2, \gcd(w_1,w_2)=1$), define the restricted partition count $c_D(n) := [q^n]\prod_{i=1}^r (1 - q^{w_i})^{-1}$, product $\Pi_D := \prod_{i=1}^r w_i$, and shifts $A_D := w_1 w_2$, $B_D := w_1 w_2 + \sum_{i=3}^r w_i$. Then for all $n \ge 0$,
    $$\frac{(n - A_D)_+^{r-1}}{(r-1)!\,\Pi_D} \le c_D(n) \le \frac{(n + B_D)^{r-1}}{(r-1)!\,\Pi_D}.$$
    This closes even $k \in \{6,8,10,12,14,16\}$ ($M_{\text{env}} \le 2525$, starting at $M \ge 16$ because $d_6(8) = d_6(11) = d_{10}(15) = -1$), all 45/45 (C) pairs ($N_{\text{env}} \le 2367$), and all 36/36 (D) pairs ($N_{\text{env}} \le 3682$) via exact integer verification up to $N \le 3700$ (0 failures; reproduced in `verify_sundaram_effective_strip.py` together with $F_{T_4}(k,m) \ge 0$ for all $k \in [1,17], m \in [5,3700]$).
- **(D) Odd-$b$ step** ($A(k,b,N) := F_{T_4}(k,N) - F_{T_4}(k,N-b) \ge F_{T_4}(b-1, N-k-1)$, odd $k \ge 3$, odd $b \in [3, k]$, $N \ge k+1+b$): **PROVED UNCONDITIONALLY** for all $k \le 17$ (36/36 pairs, Corollary 9.4) and for the boundary $b = k$ for all odd $k \ge 19$ (since $A(k,k,N) - F_{T_4}(k-1,N-k-1) = \sum_{M=N-k}^N d_{k-1}(M) \ge 0$).

---

## 6. Single Remaining Open Block and Exact Obstructions

The **only** remaining open step to make $T_4(m, \tau) \ge 0$ ($m \ge 5$) and Theorem 8D ($\kappa \le \frac{1}{2}\ln n$ for all $\alpha \vdash \kappa$) unconditional is:

> **Open Block (D-Interior):** For all odd $k \ge 19$, odd $b \in [3, k - 2]$, and $N \ge k + 1 + b$,
> $$A(k, b, N) := F_{T_4}(k, N) - F_{T_4}(k, N - b) \ge F_{T_4}(b - 1, N - k - 1).$$

Numerically, the margin is wide even at the tightest boundary points ($k=19$: $\min_{N<2k} = +14$ at $(19,3,23)$ and $\min_{N\ge 2k} = +62$ at $(19,3,38)$; $k=21$: $+17$ and $+91$; $k=25$: $+27$ and $+181$). However, two natural local proof strategies fail at exact, documented obstructions:

1. **Local kernel positivity ($b$-fixed $s=(k-b)/2$ induction):** Let $A(k, b; q) := \sum_{N \ge 0} A(k, b, N) q^N$ and $D_{k-2}(q) := (q^4 + q - 1) B_{k-2}(q) = \sum_{M \ge 0} d_{k-2}(M) q^M$. Then
   $$A(k, b; q) - q^2 A(k-2, b; q) = K(k, b; q)\, D_{k-2}(q), \qquad K(k, b; q) := \frac{1 - q^2(1+q^{k-1})(1-q^k)}{(1+q^{k-1})(1-q^k)} \frac{1-q^b}{1-q}.$$
   Pure coefficient nonnegativity of $K(k,b;q)$ systematically fails at $[q^b] = -1, [q^{b+1}] = -1$, and $[q^{k-1}] = -1$ (verified for $(13,7)$ and $(19,3)$ in `verify_sundaram_effective_strip.py`).
2. **Local $\Phi_1$-residue shifted injections for the two-layer sum $w_j(N) := d_j(N) + d_j(N-1) \ge w_j(N-s)$ ($s \in \{3,4,5\}$):**
   - $s = 3$: A direct $+3$ shift maps the smaller residue stratum of $\Phi_1$ injectively into the larger stratum, but the remaining unmapped $\Phi_1$-residues hit three non-local families (first appearing at $j=18, M=15$, requiring a $j$-dependent growing trade by $j=22, M=24$, and non-local largest-part splits by $j=18, M=25$).
   - $s = 4$: Single-layer monotonicity $d_j(M) \ge d_j(M-4)$ fails outright at $d_{18}(23) = 3 < 4 = d_{18}(19)$ and $d_{22}(27) = 5 < 6 = d_{22}(23)$ (verified in `verify_sundaram_effective_strip.py`), forcing cross-layer maps between $d_j(M)$ and $d_j(M-1)$, while a naive $+4$ shift collides with existing $\Phi_1$ image branches at $M = 17$.
   - $s = 5$: A naive $+5$ part insertion collides with $\Phi_1$ image branches at $M = 10$ and leaves residues containing the odd part 5 unmapped.

Closing Open Block (D-Interior) therefore requires a global (non-local) analytic envelope or a multi-layer combinatorial injection utilizing cancellations inside $D_{k-2}(q)$.

---

## 7. References

1. S. Sundaram, *On a positivity conjecture in the character table of $S_n$*, Electron. J. Combin. 26(1) (2019), #P1.1 (`arXiv:1808.01416`).
2. L. Yang, *An Asymptotic Form of Sundaram's Conjecture*, preprint, December 17, 2026 (`arXiv:2612.28218v1`).
