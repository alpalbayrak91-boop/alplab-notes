# Divisive Normalization-Thompson Bridge (v1.0.0)

- **Former/Source Zenodo Record:** `10.5281/zenodo.25620654` (2026-12-25, originally published in Turkish)
- **English Translations:** [`divnorm_thompson_technical_note_en.md`](divnorm_thompson_technical_note_en.md) · [`independent_review_report_en.md`](independent_review_report_en.md) · [`zenodo_readme_en.md`](zenodo_readme_en.md)
- **Original Turkish Files & Lean/Python Code (byte-for-byte):** [`./zenodo/`](zenodo/)
- **License:** Technical notes, logs, and translations under CC-BY-4.0; Lean 4 and Python code under MIT (see root [`LICENSE`](../LICENSE)).

## What is shown
Connects discrete-time Carandini-Heeger divisive normalization `F_i(x) = b_i / (sigma_i + sum_j V_{ij} x_j^p)` on `R_{>0}^n` to Thompson part-metric contraction and boundary-fixed `(x, 1)` Sinkhorn scaling. Includes: (1) 26 Lean 4 theorems across `divnorm_thompson_core.lean` (12 theorems, 0 Mathlib), `divnorm_real_banach.lean` (5 theorems: `p * q_{W,p}` contraction for `0 < p <= 1`, unique fixed point, 1/2/3-step global rates, calculus-free sharpness at `x = U`), and `divnorm_p_gt_1_spectral.lean` (9 theorems: real-spectrum Jacobian similarity `DF(x*) = -p D_{x*} A* D_{x*}^{-1}`, exact `n = 1` global 2-cycle threshold and uniqueness via hyperbolic `Phi_p(w)`, and `n = 2, 3` witnesses); (2) an exact rational counterexample (`n = 2, p = 2`, strictly positive `V > 0`, Sturm-verified unique fixed point `x* = (5/2, 1/4)`, `2 * rho(A*(x*)) = 0.42065401 < 1`) where trajectories trap in a stable 2-cycle; and (3) the monotone `F^2` extremal-orbit sandwich criterion (`x_- = x_+`) for global convergence and separation of discrete-time period-doubling (`lambda = -1`) from continuous-time ORGaNICs.

## How it was verified
- Six independent Lean 4 kernel checkers (`Lean default`, `Lean paranoid`, `lean4lean` [28,158 declarations], `nanoda`, `con-leche` [28,161], `con-ron` [28,161]) under `leanprover/lean4:v4.37.0-rc1` with standard axioms `[propext, Classical.choice, Quot.sound]` and zero `sorryAx` (`zenodo/lean_gate_stdout.txt`).
- Zero-dependency Python verification script (`zenodo/divnorm_thompson_repro.py`) matching 40/40 lines of `zenodo/python_repro_stdout.txt`.
- File checksums verified 14/14 against Zenodo MD5s and `zenodo/SHA256SUMS.txt`.

## What was not verified
- Complex spectrum `spec_C(DF(x*))`, Perron-Frobenius theory, open-neighborhood local attraction of `(1, 2)`/`(2, 1)`, the 576-point `n = 2` 4-quadrant basin grid, and the `V > 0` Sturm/trapping-box counterexample are proved analytically/numerically rather than inside Lean 4 (a follow-up Lean formalization of the sandwich/counterexample was drafted separately).
- Three finite witnesses in `divnorm_thompson_core.lean` (`witness_sigma0_period2`, `witness_p2_bifurcation_and_wta`, `witness_qL_fails_on_LU`) are `Nat` `decide` cross-multiplications, and the 3,000 `0 < p < 1` cases in Task 1 of `divnorm_thompson_repro.py` test ray perturbations at `x = U`.
- No external journal peer review or typeset LaTeX/PDF manuscript is included.

## AI contribution
Large language models drafted the Lean 4 proofs, Python verification script, pre-release mathematical review, Turkish technical note, and English translations, and ran the mechanical kernel checks under Alp Albayrak's direction.
