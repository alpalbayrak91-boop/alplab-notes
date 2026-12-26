# Power-TRACE × PERM Methodological Commentary and Diagnostic Code Archive (v1.0.0)

**Author:** Alp Albayrak (Independent Researcher, Istanbul, Turkey; ORCID: `0009-0008-9737-4477`)  
**Date:** 2026-12-25  
**License:** CC-BY-4.0

## Overview

This archive accompanies an independent secondary evaluation of Power-TRACE / Power-Seek (Ghosh et al., 2026, bioRxiv `10.64898/2026.12.05.771560`) across the four lineage-barcoded scRNA-seq datasets curated in PERM (Büschel et al., 2026, bioRxiv `10.64898/2026.11.28.769752`; Zenodo `10.5281/zenodo.24590499`; GitHub `https://github.com/marrlab/PERM`).

## Archive Contents

- `powertrace_perm_methodological_note.md` — Concise English methodological commentary for single-cell lineage-reconstruction researchers.
- `appendix_full_benchmark_report.md` — Full benchmark technical report (Experiments 1–5) as an appendix.
- `exp5b_topexpr_split.py` — Inductive (`TopExpr_src->tgt`, `TopExpr_train`) vs. transductive (`TopExpr_tgt`, `TopExpr_test`) evaluation at exact G = 200.
- `exp5c_within_state_genesets.py` — Within-state (25 × 4 clones) cross-group transfer (0% clone overlap) and within-group clone-disjoint train/test evaluation.
- `exp5d_topexpr_mechanism.py` — Detection/CV-matched background (`DetCVMatch`), ribosomal/MT-excluded top-expression (`Top_noRiboMT`), and consecutive expression-band comparisons.
- `exp5e_binomial_thinning.py` — Raw integer UMI binomial thinning (`Thin_1to1` and `Thin_global`) holding the `Top_1-200` gene identities fixed.
- `zenodo_metadata.json` — Zenodo v1.0.0 metadata record.
- `SHA256SUMS.txt` — Cryptographic SHA-256 checksums for all archived files.

## Scope and Reproducibility Disclosure

- **Not a full end-to-end reproduction package:** This deposit archives only the four preserved Python scripts (`exp5b`–`exp5e`) corresponding to Section 8 of the appendix report (inductive/transductive `TopExpr` splits, within-state 25 × 4 clone-disjoint transfers, `DetCVMatch` mechanism controls, and raw-UMI binomial thinning). Scripts for Experiments 1–4 (Appendix Sections 3–6) are not included.
- **No redistribution of raw PERM data:** Raw `.h5ad` matrices (`Harmange.h5ad`, `Michaels.h5ad`, `Weinreb.h5ad`, `Bandler.h5ad`) and supplementary CSV tables (`Suppl_Data_S6_memory_gene_lists_per_method.csv`, `Suppl_Data_S7_consensus_memory_genes.csv`) are **not** redistributed here. Download them directly from the upstream PERM Zenodo dataset: `https://doi.org/10.5281/zenodo.24590499`.

## Running the Archived Scripts (`exp5b`–`exp5e`)

1. Install Python 3.10+ with `h5py`, `numpy`, `pandas`, `scipy`, and `scikit-learn`.
2. Download `lineage_datasets.zip`, `Suppl_Data_S6_memory_gene_lists_per_method.csv`, and `Suppl_Data_S7_consensus_memory_genes.csv` from `10.5281/zenodo.24590499`.
3. Extract `lineage_datasets.zip` to `/tmp/perm_h5ad/lineage_datasets/` (containing `Harmange.h5ad`, `Michaels.h5ad`, `Weinreb.h5ad`, `Bandler.h5ad`), place the two CSV files under `work/perm_data/`, and create `work/results/` in your working directory.
4. Run any script directly (e.g., `python3 exp5e_binomial_thinning.py`).

## Integrity Verification

```bash
sha256sum -c SHA256SUMS.txt
```

## AI Assistance Disclosure and Terms of Use

Large language models assisted with designing the diagnostic controls, writing and checking the archived Python scripts, verifying summary statistics, and drafting/editing the accompanying English commentary and appendix. All numerical claims and citations were verified against recorded outputs and primary bibliographic sources; final scientific responsibility rests with the author. Released exclusively for civilian, non-military open-science purposes under Zenodo Terms of Use v1.3.
