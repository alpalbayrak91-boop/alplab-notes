# Power-TRACE on the PERM Four-Tissue Benchmark (v1.0.0)

- **Former/Source Zenodo Record:** `10.5281/zenodo.25635439` (2026-12-25)
- **Companion Upstream Issue:** [`marrlab/PERM#1`](https://github.com/marrlab/PERM/issues/1)
- **Original Files (byte-for-byte):** [`./zenodo/`](zenodo/)
- **License:** Prose reports under CC-BY-4.0; Python diagnostic scripts under MIT (see root [`LICENSE`](../LICENSE)).

## What is shown
An independent methodological audit of Power-TRACE / Power-Seek (Ghosh et al., 2026) evaluated on the four lineage-barcoded scRNA-seq datasets in PERM (Bueschel et al., 2026, Zenodo `10.5281/zenodo.24590499`). Includes a commentary (`zenodo/powertrace_perm_methodological_note.md`), an appendix report (`zenodo/appendix_full_benchmark_report.md`), and four Experiment 5 diagnostic scripts (`exp5b`..`exp5e`) testing inductive vs. transductive `TopExpr` splits (`G = 200`), within-state `25 x 4` clone-disjoint transfers, detection/CV-matched gene controls (`DetCVMatch`), ribosomal/mitochondrial exclusions (`Top_noRiboMT`), and raw-UMI binomial thinning (`Thin_1to1`, `Thin_global`).

## How it was verified
- Diagnostic scripts `exp5b_topexpr_split.py`, `exp5c_within_state_genesets.py`, `exp5d_topexpr_mechanism.py`, and `exp5e_binomial_thinning.py` were executed against the public PERM `.h5ad` and supplementary CSV releases (`10.5281/zenodo.24590499`).
- File checksums verified 9/9 against Zenodo MD5s and `zenodo/SHA256SUMS.txt`.

## What was not verified
- **Partial script bundle:** Only the Experiment 5 diagnostic scripts (`exp5b`..`exp5e`) are included; driver scripts for Experiments 1-4 summarized in the appendix are not packaged here.
- Upstream PERM `.h5ad` matrices are not redistributed in this repository.
- No external peer review or typeset LaTeX/PDF manuscript is included.

## AI contribution
Large language models assisted in designing the diagnostic controls, writing the Python evaluation scripts, checking statistics, and drafting the commentary. Alp Albayrak directed the inquiry and holds responsibility for the contents.
