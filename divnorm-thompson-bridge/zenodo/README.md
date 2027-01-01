# A sharp spectral threshold for global convergence of recurrent divisive normalization (v2.1.0)

Unified English preprint, Lean 4 formalization, and reproducible verification package for recurrent divisive normalization (Concept DOI `10.5281/zenodo.25620653`, parent version `2.0.0` at DOI `10.5281/zenodo.25653293`).

## Package Contents (Flat Layout)

- `divnorm_spectral_threshold.pdf` — Compiled English preprint PDF.
- `divnorm_spectral_threshold.tex` — LaTeX source matching the compiled PDF.
- `fig.pdf`, `figure.py` — Threshold curve and 2-cycle vs. ODE figure and generator script.
- `divnorm_thompson_core.lean` — Pure `Init` (zero Mathlib) ordered-field core (`77` `theorem`s; `12` indexed in `MAIN_THEOREMS.txt`, including `3` axiom-free finite `Nat` witnesses).
- `divnorm_real_banach.lean` — Real Banach / Thompson metric contraction for `0 < p <= 1` (`34` `theorem`/`lemma`; `5` indexed).
- `divnorm_p_gt_1_spectral.lean` — Scalar `p > 1` threshold `kappa_c(p) = p^p/(p-1)^(p+1)`, `Phi_strictMono`, and Jacobian partials (`20` `theorem`/`lemma`; `10` indexed).
- `divnorm_sandwich_and_refutation.lean` — Extreme-limit sandwich lemma and exact rational `V > 0` unique linearly stable fixed point + 2-cycle counterexample (`41` `theorem`/`lemma`; `9` indexed).
- `divnorm_threshold.lean` — Row-sum threshold `<= kappa_c(p)` global convergence and sharpness (`6` `theorem`/`lemma`; `6` indexed).
- `BUILD_ORDER.txt`, `MAIN_THEOREMS.txt` — Ordered Lean 4 build sequence (`5` modules, `42` indexed main declarations, `178` total `theorem`/`lemma` declarations, `0` `sorry`, standard axioms only).
- `lean_gate_stdout.txt` — Multi-kernel Lean 4 verification log.
- `divnorm_stability_cert_v1_2.py`, `stability_cert_v1_2_stdout.txt` — Zero-dependency stability certificate CLI (exact `Fraction` integer-`p` row-sum/trapping-box checks, DAG finite-step collapse, and Tarjan-SCC Frobenius–Collatz–Wielandt floating-point spectral brackets) with `14/14` self-test output (`python3 -B -W error divnorm_stability_cert_v1_2.py --self-test`).
- `verify.py`, `verify_output.txt` — Exact arithmetic check of Example 1 and random-matrix numerical stress tests for Lemma 3 and Theorems 1, 2(a), and 5.
- `zenodo_metadata.json` — HTML-safe Zenodo / InvenioRDM v2.1.0 metadata (`publication_type: preprint`, `language: eng`).
- `LICENSE` — CC-BY-4.0 / MIT licensing notice.
- `SHA256SUMS.txt` — Flat SHA-256 manifest covering all payload files.

## Version Lineage

- **v1.0.0** (`10.5281/zenodo.25620654`): Initial Turkish technical note and Thompson metric / `V > 0` counterexample.
- **v2.0.0** (`10.5281/zenodo.25653293`): English preprint introducing the sharp spectral radius threshold `rho(W) <= p^p/(p-1)^(p+1)`, delay circuit equations, and `divnorm_threshold.lean`.
- **v2.1.0** (this package): Unified maintenance and verification release over `v2.0.0`, restoring `divnorm_thompson_core.lean`, adding the hardened zero-dependency `divnorm_stability_cert_v1_2.py` (`14/14` self-tests), and adopting a flat SHA-256 layout with HTML-safe Zenodo metadata.

## Reproducibility

```bash
sha256sum -c SHA256SUMS.txt
python3 -B -W error divnorm_stability_cert_v1_2.py --self-test
python3 -B verify.py
```

## Use of AI Tools

Large language models were used to find and write the proofs, the Lean code, the scripts, and the text. The paper has not been peer reviewed. The author is responsible for its content.
