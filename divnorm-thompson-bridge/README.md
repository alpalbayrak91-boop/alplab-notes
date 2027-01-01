# A Sharp Spectral Threshold for Global Convergence of Recurrent Divisive Normalization (v2.1.0)

- **Zenodo Record (v2.1.0):** `10.5281/zenodo.25857238` (Concept DOI: `10.5281/zenodo.25620653`)
- **Version Lineage:** `v2.1.0` (`10.5281/zenodo.25857238`) updates English preprint `v2.0.0` (`10.5281/zenodo.25653293`), which superseded the initial Turkish technical note `v1.0.0` (`10.5281/zenodo.25620654`).
- **Byte-for-Byte Zenodo v2.1.0 Archive (`20` files):** [`./zenodo/`](zenodo/) (`divnorm_spectral_threshold.pdf`, `divnorm_spectral_threshold.tex`, 5 Lean 4 modules, `divnorm_stability_cert_v1_2.py`, `verify.py`, `SHA256SUMS.txt`)
- **Historical v1.0.0 Archive & English Translations:** [`./legacy_v1_0_0_25620654/`](legacy_v1_0_0_25620654/) · [`divnorm_thompson_technical_note_en.md`](divnorm_thompson_technical_note_en.md) · [`independent_review_report_en.md`](independent_review_report_en.md) · [`zenodo_readme_en.md`](zenodo_readme_en.md)
- **License:** Preprint manuscript, figures, logs, and documentation under CC-BY-4.0; Lean 4 and Python code under MIT (see [`zenodo/LICENSE`](zenodo/LICENSE) and root [`LICENSE`](../LICENSE)).

## What is shown
Establishes the sharp dimension-free spectral radius threshold `rho(W) <= p^p / (p - 1)^(p + 1)` (where `W_{ij} = V_{ij} (b_j / sigma_j)^p / sigma_i`) for global convergence of recurrent divisive normalization `F_i(x) = b_i / (sigma_i + sum_j V_{ij} x_j^p)` on the positive orthant when `p > 1`, with no symmetry or irreducibility assumption, and proves the same threshold governs global convergence of the associated circuit differential equations for all time constants and constant delays. Combines this with the `0 < p <= 1` Thompson-metric Banach contraction bridge, the pure-`Init` (zero-Mathlib) ordered-field core (`p = 1`), and an exact rational `V > 0` counterexample (`n = 2, p = 2`) where a unique linearly stable fixed point coexists with a stable period-two orbit.

## How it was verified
- **Lean 4 formalization (`5` modules, `42` indexed main declarations in `zenodo/MAIN_THEOREMS.txt`, `178` total `theorem`/`lemma` declarations):** `divnorm_thompson_core.lean` (pure `Init`, `77` declarations), `divnorm_real_banach.lean` (`34`), `divnorm_p_gt_1_spectral.lean` (`20`), `divnorm_sandwich_and_refutation.lean` (`41`), and `divnorm_threshold.lean` (`6`), checked across six independent Lean 4 kernels (`Lean default`, `Lean paranoid`, `lean4lean` [28,454], `nanoda`, `con-leche` [28,457], `con-ron` [28,457]) using only the three standard axioms (`zenodo/lean_gate_stdout.txt`).
- **Zero-dependency Python stability certificate & stress tests:** `zenodo/divnorm_stability_cert_v1_2.py` (`14/14` built-in self-tests; exact `Fraction` integer-`p` row-sum and `F^2` trapping-box checks, topological DAG collapse, and Tarjan-SCC Frobenius-Collatz-Wielandt floating-point spectral bounds) and `zenodo/verify.py` (`zenodo/verify_output.txt`).
- **Cryptographic manifest:** All `19` payload files verified against `zenodo/SHA256SUMS.txt` (`sha256=c03b977b85b54e84e27bddecf71605de10978b7746ffde94e8cad1023028a27f`).

## Scope of formalization
- Machine-checked in Lean 4 (Table 1 of `zenodo/divnorm_spectral_threshold.pdf`): the extremal-orbit sandwich criterion, the scalar threshold `Phi_strictMono`, the two-point convexity inequality, global convergence under row sums `<= kappa_c(p)` and failure above `kappa_c(p)`, Jacobian partials, `0 < p <= 1` Thompson contraction (`Real` Mathlib and `p = 1` `OrdField` pure `Init`), and uniqueness/linear-stability/trapping of the `V > 0` counterexample.
- Proved analytically in the manuscript (not formalized in Lean 4): the general spectral-radius homotopy step (`rho(W) <= kappa_c(p)` beyond row sums), constant-delay DDE global stability, and Bendixson/Poincare-Bendixson continuous-time convergence of the 2D example.

## AI contribution
Large language models were used to find and write the proofs, the Lean 4 modules, the Python scripts, and the manuscript under Alp Albayrak's direction. The preprint has not undergone external journal peer review; the author is responsible for its content.
