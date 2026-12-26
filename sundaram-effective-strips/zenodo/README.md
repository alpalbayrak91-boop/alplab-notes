# Sundaram's Conjecture: Effective Long-Column Strips, Unconditional Hook Strip, and Exact Reduction of T4 Positivity (v1.0.2)

- **Author:** Alp Albayrak (Independent Researcher, Istanbul, Türkiye · ORCID: `0009-0008-9737-4477`)
- **Date:** 2026-12-25
- **License:** CC BY 4.0 (`LICENSE`)
- **Language:** English (`eng`)

## Overview

Sheila Sundaram (2018/2019, `arXiv:1808.01416`, *Electron. J. Combin.* 26(1) #P1.1) conjectured that the unweighted partial row sums $S_\lambda(\mu) = \sum_{\nu \le \mu} \chi^\lambda(\nu)$ in the character table of $S_n$ (ordered reverse-lexicographically) are nonnegative for all $n \ge 1$ and $\lambda, \mu \vdash n$. On December 17, 2026, Lijie Yang (`arXiv:2612.28218v1`) proved an asymptotic form for sufficiently large $n \ge N_0$, leaving the long-column strip $\lambda = (n - \kappa, \alpha)'$ without an effective threshold.

This research summary note and partial verification archive provides (with full proofs of Theorems 1–8D and the multi-branch combinatorial injections appearing in the companion manuscript):

1. **Formalized Pure Lean 4 Core Lemma (`sundaram_revlex_mono.lean`):** Machine-checked proof (0 Mathlib imports, 0 `sorry`, 0 warnings; axioms `[propext, Classical.choice, Quot.sound]`) of Universal Reverse-Lexicographic Insertion Monotonicity, sign-parity shift, and the Hockey-Stick identity underlying the universal $T_\rho^-$ reduction.
2. **Summary of Unconditional Effective Results (`sundaram_effective_strip_note.md`):**
   - Complete unconditional closure of the $\kappa = 2, 3, 4$ long-column strips (10 infinite families) for all $n \ge 1$.
   - Effective Fixed-$\kappa$ Long-Column Theorem (Theorem 6).
   - Universal SYT Descent and Subshape Bijection bounds: $G_\alpha(\varphi^{-1}) \ge 0.135956\, f^\alpha \varphi^\kappa > 0$ (Theorem 8A) and $c_s(\alpha) \ge 0.01279\, f^\alpha \binom{s-1}{\kappa-1} > 0$ for all $s \ge \lceil 3.5\kappa \rceil$ (Theorem 8B).
   - Unconditional effective strip $\kappa \le \frac{1}{2}\ln n$ (for $n \ge C_0 \kappa^2 2^{7\kappa/4}$ with an explicit computable constant $C_0 > 0$) for the hook family $\alpha = (1^\kappa)$ (Theorem 8C).
3. **Exact Reduction of the General-$\alpha$ Effective Strip to a Single Open Block:** Reduction of $T_4(m, \tau) \ge 0$ ($m \ge 5$) to four pure-$\beta_k$ inequalities (A)–(D), with unconditional proofs of (A), (B), (C) for all $k \ge 1$, plus (D) for $k \le 17$ and boundary $b = k$ for all odd $k \ge 19$. The general-$\alpha$ effective strip $\kappa \le \frac{1}{2}\ln n$ (Theorem 8D) remains conditional **solely** on the single open interior block of (D): odd $k \ge 19$, odd $b \in [3, k - 2]$, $N \ge k + 1 + b$. Exact local-kernel and shifted-injection obstructions for this block are explicitly documented.

## Package Contents

| File | Description |
|---|---|
| `README.md` | Archive overview, verification scope, and reproduction commands |
| `LICENSE` | Creative Commons Attribution 4.0 International (CC BY 4.0) |
| `sundaram_effective_strip_note.md` | Research summary note (definitions, theorem statements, $T_4$ reduction, open block, obstructions) |
| `sundaram_revlex_mono.lean` | Pure Lean 4 Core formalization of revlex insertion monotonicity and Hockey-Stick |
| `lean_verify_stdout.txt` | Exact Lean 4 verification stdout (`exit_code = 0`, standard axioms only) |
| `verify_sundaram_effective_strip.py` | Zero-dependency Python 3 verification script for Sections 4–6 |
| `python_repro_stdout.txt` | Exact stdout captured from `verify_sundaram_effective_strip.py` |
| `zenodo_metadata.json` | Zenodo v1.0.2 submission metadata |
| `SHA256SUMS.txt` | Cryptographic SHA-256 manifest of all archive files |

## Scope of Python Verification (`verify_sundaram_effective_strip.py`)

The bundled zero-dependency Python script independently verifies the following six computational blocks from Sections 4–6 (and does **not** re-execute the $\kappa \le 4$ finite checks or the 112 cyclotomic certificates of Theorem 2-T, which belong to the companion manuscript):

1. Exact dynamic-programming verification of $T_4(m, \tau) \ge 0$ for all $m \in [5, 35]$ and $\tau \vdash m$.
2. Exact polynomial expansion of $P(q) = (q^4 + q - 1)\prod_{u \in \{1,3,5,7,9\}}(1 + q^u)$ (confirming negative terms occur only at $q^0$ and $q^3$) and finite checks of $d_j(M) \ge 0$ for $j \in [18, 22]$, $M \in [4, 35]$.
3. Corollary 9.4 finite base cases up to $N \le 3700$: $F_{T_4}(k, m) \ge 0$ for all $k \in [1, 17]$, $m \in [5, 3700]$; $d_k(M) \ge 0$ for even $k \in \{6, 8, 10, 12, 14, 16\}$ and $M \in [16, 3700]$ (noting the exact negative values $d_6(8) = d_6(11) = d_{10}(15) = -1$ below $M = 16$); all 45/45 (C) pairs; and all 36/36 (D) pairs.
4. Boundary margins for Open Block (D-Interior) at $k \in \{19, 21, 25\}$.
5. Exact algebraic obstructions: negative coefficients $[q^b] = [q^{b+1}] = [q^{k-1}] = -1$ in $K(k, b; q)$ for $(13, 7)$ and $(19, 3)$, and the single-layer monotonicity failures $d_{18}(23) = 3 < 4 = d_{18}(19)$ and $d_{22}(27) = 5 < 6 = d_{22}(23)$.
6. Section 4 hook-family identity $c_s((1^\kappa)) = (-1)^{\kappa - s} q_{\text{odd}}(s)$ for $\kappa \in [1, 12]$, $s \in [0, \kappa - 1]$ (exact integers), together with numerical evaluation of $Q_{\text{odd}}(\varphi^{-1}) \approx 3.9854$ and $\varphi_4^4 \approx 3.6297$.

## Quick Reproduction

```bash
sha256sum -c SHA256SUMS.txt
PYTHONDONTWRITEBYTECODE=1 python3 -B verify_sundaram_effective_strip.py
lean sundaram_revlex_mono.lean
```

## AI-Assistance Disclosure & Terms

Large language models assisted with proof drafting, Lean 4 formalization, and verification scripting. Every Lean theorem in `sundaram_revlex_mono.lean` was independently checked by the Lean 4 kernel (`exit_code = 0`, zero `sorry`, standard axioms only), and the six Section 4–6 computational blocks listed above were independently verified by `verify_sundaram_effective_strip.py`. Final scientific responsibility rests with the author. Published strictly for civilian, non-military open science under Zenodo Terms of Use v1.3.
