# Divisive Normalization-Thompson Bridge (v1.0.0)

> **English Translation Note:** This is a complete English translation of the archived Turkish file [`zenodo/README.md`](zenodo/README.md) from Zenodo record `10.5281/zenodo.25620654`, preserved byte-for-byte in `./zenodo/`.

- **Author:** Alp Albayrak (Independent Researcher, Istanbul, Turkiye; ORCID: `0009-0008-9737-4477`)
- **Date:** 2026-12-25
- **Original Archive License:** CC-BY-4.0 (`zenodo/LICENSE`)
- **Original Language:** Turkish (`tur`)

## Summary

This reproducible technical note and formal verification archive presents Thompson-metric contraction laws on the positive orthant for the discrete-time divisive normalization map

$$F_i(x) = \frac{b_i}{\sigma_i + \sum_{j=1}^n V_{ij} x_j^p}, \qquad b > 0, \; \sigma > 0, \; V \ge 0, \; p > 0$$

covering general Banach contraction in the $ 0 < p \le 1$ regime, the separation between local spectral stability ($p \cdot \rho(A^*) < 1$) and global period-doubling or multistability in the $p > 1$ regime (including a 2-cycle counterexample under strictly positive $V > 0$ with a unique fixed point, together with the monotone $F^2$ extremal-orbit sandwich criterion), and formal proofs of 26 Lean 4 theorems verified across six independent kernels.

## Archive Files (`./zenodo/`)

| File | Description |
|---|---|
| `divnorm_thompson_technical_note.md` | Revised main technical note (Turkish original; English translation: `../divnorm_thompson_technical_note_en.md`) |
| `divnorm_thompson_core.lean` | Core Thompson / upper-box / partial-sigma Lean 4 file (12 theorems) |
| `divnorm_real_banach.lean` | Real Banach contraction and general $ 0 < p \le 1$ bound (5 theorems) |
| `divnorm_p_gt_1_spectral.lean` | $p > 1$ real spectral similarity and witness theorems (9 theorems) |
| `SIRA.txt` | Compilation order for the three Lean 4 files |
| `ANA_TEOREMLER.txt` | Full list of the 26 verified theorem names |
| `lean_gate_stdout.txt` | Six-kernel independent Lean 4 verification log (`default`, `paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) |
| `divnorm_thompson_repro.py` | 6-task pure Python standard-library reproduction script |
| `python_repro_stdout.txt` | 40-line raw stdout of the reproduction script |
| `independent_review_report.md` | Pre-revision independent referee report (Turkish original; English translation: `../independent_review_report_en.md`) |
| `zenodo_metadata.json` | Zenodo metadata record (`language: tur`, `cc-by-4.0`) |
| `LICENSE` | Creative Commons Attribution 4.0 International license text |
| `SHA256SUMS.txt` | SHA-256 digests of all 13 payload files |

## Verification and Reproduction

```bash
cd zenodo
sha256sum -c SHA256SUMS.txt
python3 -B divnorm_thompson_repro.py | diff -u python_repro_stdout.txt -
```

## AI Usage Disclosure

Mathematical proof drafts, Lean 4 formalizations, the pre-revision review analysis, and reproduction scripts were prepared with assistance from large language models; all formal theorems were verified by six independent Lean 4 kernels, and numerical and exact rational computations were verified by independent Python executions. Final scientific responsibility rests with the author.

## Terms of Use and New Record Rationale

Released solely for civilian, non-military open-science purposes in accordance with Zenodo Terms of Use v1.3. Version 1.0.0 was created as a new record because no prior Zenodo record existed for this work.
