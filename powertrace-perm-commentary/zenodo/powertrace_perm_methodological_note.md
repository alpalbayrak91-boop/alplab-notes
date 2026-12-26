# Methodological Commentary on Benchmarking Label-Free Single-Cell Lineage Reconstruction: Clone-Size Dilution, State-Axis False Positives, and Expression-Depth Confounding in Power-TRACE on the PERM Benchmark

**Version:** 1.0.0  
**Date:** 2026-12-25  
**Author:** Alp Albayrak (Independent Researcher, Istanbul, Turkey; ORCID: `0009-0008-9737-4477`)  
**License:** CC-BY-4.0  
**Scope:** Independent secondary evaluation and methodological commentary on Power-TRACE / Power-Seek (Ghosh et al., 2026, bioRxiv `10.64898/2026.12.05.771560`) across the four lineage-barcoded scRNA-seq datasets curated in PERM (Büschel et al., 2026, bioRxiv `10.64898/2026.11.28.769752`; Zenodo `10.5281/zenodo.24590499`; repository `https://github.com/marrlab/PERM`).

> **Archive Scope Notice:** This Zenodo deposit contains this methodological commentary, a full benchmark technical report as an appendix (`appendix_full_benchmark_report.md`), and the four preserved Python analysis scripts (`exp5b_topexpr_split.py`, `exp5c_within_state_genesets.py`, `exp5d_topexpr_mechanism.py`, `exp5e_binomial_thinning.py`) covering the clone-disjoint transfer, within-state stratification, expression-mechanism, and binomial-thinning controls. It is **not** a complete end-to-end reproduction package for Experiments 1–4 in the appendix, and it does **not** redistribute raw PERM `.h5ad` files or supplementary tables, which must be obtained directly from the upstream PERM deposit (`10.5281/zenodo.24590499`).

---

## 1. Context and Summary of Main Observations

Label-free lineage reconstruction from single-snapshot scRNA-seq relies on the premise that heritable transcriptional memory induces structured, low-dimensional covariance among clonally related cells. Power-TRACE (Ghosh et al., 2026) formalizes this idea by combining two barcode-free spectral diagnostics—the power-law decay exponent α of the cell–cell covariance eigenspectrum and the rank-correlation diagnostic ρ_KS,rank—with normalized graph-Laplacian spectral clustering, and pairs them with Power-Seek for unsupervised memory-gene discovery. Independently, the PERM benchmark (Büschel et al., 2026) assembled four lineage-barcoded datasets spanning nine experimental groups (47,026 barcoded cells total; 39,470 cells in clones of size ≥ 2) alongside per-method gene rankings (`CORAL`, `GEMLI`, `ClonePair`, and `Power-Seek`) and consensus memory-gene lists:

- **Harmange et al. (2023)** (`10.1038/s41467-023-41811-8`): WM989 human melanoma (`E`, `M`; 8,000 cells).
- **Michaels et al. (2024)** (`10.1016/j.cels.2024.11.001`): hPSC-derived T, myeloid, and mast progenitors (`T1`, `T2`; 3,948 cells).
- **Weinreb et al. (2020)** (`10.1126/science.aaw3381`): mouse hematopoietic stem and progenitor cells (`2.0`, `4.0`, `6.0`; 24,908 cells).
- **Bandler et al. (2022)** (`10.1038/s41586-021-04237-0`): *in vivo* developing mouse forebrain (`E13`, `E14`; 10,170 cells).

Evaluating Power-TRACE across these nine barcoded groups highlights three methodological pitfalls that directly affect how researchers interpret barcode-free spectral diagnostics and benchmark memory-gene selectors:

1. **Unadjusted α–ARI comparisons collapse via two opposite mechanisms:** Across all nine raw groups, α_full does not significantly predict best Power-TRACE Adjusted Rand Index (ARI; Spearman ρ = +0.367, p = 0.332; Pearson r = +0.038, p = 0.922). Equalizing clone size (40  clones × 5  cells) and stratifying by cell state separates two distinct causes: severe **singleton/clone-size dilution** in Bandler (*in vivo* forebrain) and a **differentiation/state-axis false positive** in Michaels (hPSC progenitors).
2. **Clone-disjoint transfer favors barcoded selectors over Power-Seek, while consensus trails the best single barcoded selector:** At fixed gene count (G = 200) and 0% clone overlap, PERM consensus genes (`Cons_ge2`) outperform `Power-Seek` in **7/7** group-level transfer directions (1.28×–4.39×) and **9/9** within-state directions, yet trail at least one individual barcoded selector (`CORAL` or `ClonePair`) in **6/7** group-level and **8/9** within-state directions.
3. **High-expression baselines are strong in deep cohorts, and binomial thinning isolates UMI depth / Poisson SNR:** Selecting simply the top 200 expressed genes inductively from the source group (`TopExpr_src->tgt`) achieves high within-state ARI in Harmange WM989 (`0.4235` in `nres`, `0.4751` in `primed`; 84.0–89.5% top-200 gene overlap across groups). Holding gene identity 100% fixed and binomially thinning raw integer UMI counts of `Top_1-200` down to detection- and CV-matched background levels (`DetCVMatch`) closes **94.0%–100%+** of the `Top_1-200` vs. `DetCVMatch` ARI gap in **6/6** tested cohorts under global thinning (and **62.4%–100%+** in **5/6** under gene-wise 1-to-1 thinning). In contrast, in Weinreb and Bandler, barcoded memory genes clearly outperform both `TopExpr` and `DetCVMatch`.

Throughout this note, barcoded clonal ARI is treated as an operational clustering proxy sensitive to clone sampling, transcriptional state mixing, and measurement noise—not as a noiseless ground truth of biological memory.

---

## 2. Why Raw α–ARI Collapses: Singleton Dilution vs. State-Axis False Positives

Across the nine unadjusted PERM groups, both barcode-free metrics strongly track the true intra-clone correlation separation (KS_true): α_cl (Pearson r = +0.929, p = 0.0003; Spearman ρ = +0.800, p = 0.0096) and ρ_KS,rank (Pearson r = -0.930, p = 0.0003; Spearman ρ = -0.783, p = 0.0125). Furthermore, α_full correlates with the overlap hit rate of top-300 `Power-Seek` genes against barcoded selectors (`ps_hit_rate`, Spearman ρ = +0.717, p = 0.0298). Yet α_full fails to predict raw spectral-clustering ARI (ρ = +0.367, p = 0.332). In raw data, the singleton fraction alone strongly anti-correlates with Power-TRACE best ARI (ρ = -0.829, p = 0.0058).

### 2.1 Clone-Size and Singleton Dilution in Bandler (*In Vivo* Mouse Forebrain)

In raw `Bandler E13` and `E14`, singletons account for **53.2%** and **49.5%** of barcoded cells, depressing raw Power-TRACE best ARI to `0.0188` (`K=100`) and `0.0114` (`K=300`), respectively. In `Bandler E14`, the unadjusted full-dataset exponent (α_full = 1.053) also drops sharply to α_cl = 0.436 on the clone-intact 3,000-cell clustering subset.

When all eligible cohorts are equalized to an identical clone-size design (M = 40 clones × s = 5 cells = 200 cells, 5 random seeds, K = 40), Bandler's apparent failure disappears:

| Dataset | Group | α (mean ± SD) | ρ_KS,rank | PT ARI (K=40) | PCA ARI (K=40) | Jump vs. Raw PT Best ARI |
|---|---|---:|---:|---:|---:|---:|
| Harmange | E | 0.387 ± 0.027 | -0.148 | 0.3260 ± 0.0237 | 0.1250 | 1.22× |
| Harmange | M | 0.361 ± 0.012 | -0.136 | 0.1659 ± 0.0423 | 0.0833 | 0.81× |
| Bandler | E13 | 0.365 ± 0.005 | -0.097 | 0.1256 ± 0.0189 | 0.0860 | **6.68×** |
| Bandler | E14 | 0.305 ± 0.021 | -0.120 | 0.1047 ± 0.0419 | 0.0718 | **9.18×** |
| Weinreb | 6.0 | 0.278 ± 0.096 | -0.085 | 0.0771 ± 0.0090 | 0.0693 | 3.25× |
| Weinreb | 4.0 | 0.227 ± 0.023 | -0.084 | 0.0746 ± 0.0092 | 0.0420 | 8.78× |
| **Michaels** | **T2** | **0.406 ± 0.019** | **-0.209** | **0.0603 ± 0.0177** | **0.0493** | 2.94× |

Under equalized 40 × 5 sampling, `Bandler E13` increases **6.68×** (`0.1256`) and `Bandler E14` increases **9.18×** (`0.1047`), outperforming PCA+k-means by **+46.0%** (`E13`) and **+45.8%** (`E14`). Restricting further to a single transcriptional state within `Bandler E14` (`tx_state_0`, 25 × 4 clones) yields Power-TRACE ARI = **0.1776** vs. PCA = **0.0783** (**2.27×**), confirming measurable within-state clonal structure in *in vivo* developing forebrain once singleton dilution is removed.

### 2.2 State-Axis False Positive in Michaels (hPSC Progenitors)

Even after exact 40 × 5 clone-size equalization, the correlation across all n = 7 cohorts remains non-significant (α vs. ARI: Spearman ρ = +0.214, p = 0.645; ρ_KS,rank vs. ARI: ρ = -0.214, p = 0.645). The single decisive outlier is `Michaels T2`: it exhibits the **highest** α = 0.406 ± 0.019 and the **strongest negative** ρ_KS,rank = -0.209 across all seven cohorts, yet produces the **lowest** Power-TRACE ARI (`0.0603 ± 0.0177`, below both Weinreb 4.0 and 6.0). In raw `Michaels T1`, the same pattern appears even more starkly (α = 0.724, KS_true = 0.611, ρ_KS,rank = -0.737, yet PT best ARI = `0.0259` vs. PCA `0.0285`).

Crucially, this discrepancy persists **within annotated cell types** in `Michaels T2` (25 × 4 clones):
- `Myeloid Progenitors`: α = 0.440, ρ_KS,rank = -0.307 → PT ARI = `0.0384`.
- `Progenitor T Cells`: α = 0.366 → PT ARI = `0.0160`.

As a post-hoc sensitivity diagnostic, removing `Michaels T2` leaves n = 6 equalized cohorts in which both α (ρ = +0.943, p = 0.0048) and ρ_KS,rank (ρ = -0.943, p = 0.0048) nearly perfectly rank-order Power-TRACE ARI. Because n = 6 is small and leave-one-out selection is exploratory, this should be interpreted descriptively rather than as a confirmatory test; nevertheless, it demonstrates a concrete failure mode for label-free diagnostics: strong low-dimensional transcriptional covariance (such as continuous differentiation trajectories or progenitor sub-states) can inflate α and produce strongly negative ρ_KS,rank without yielding recoverable clonal clusters.

---

## 3. Clone-Disjoint Transfer (G = 200, 0% Clone Overlap): Consensus vs. Single Selectors

In-sample gene selection (evaluating PERM consensus lists on the same clones used to construct them) can introduce optimistic bias—for example, in `Harmange E->M`, `Cons_ge2` drops by **29.2%** from `0.2607` (in-sample) to `0.1846` (clone-disjoint out-of-sample). Similarly, comparing gene sets of unequal size confounds performance: shrinking all selectors from G = 200 to G = 55 reduces ARI by 40–60% across methods (e.g., `Harmange E->M` `CORAL`: `0.2106` → `0.1157`; `Bandler E13->E14` `CORAL`: `0.1175` → `0.0350`), explaining why smaller `Cons_ge3` sets underperform `Cons_ge2`.

To remove both confounds, genes were selected strictly in the source group (`src`) at exact G = 200 and evaluated on target-group (`tgt`) clones with **0% clone overlap** (removing 270 shared clones in `Michaels T1->T2` and 1,980 shared clones in `Weinreb 4.0<->6.0`; `Harmange E<->M` and `Bandler E13<->E14` have 0 shared clones):

| Transfer (`src->tgt`) | Power-Seek | **Cons_ge2** | CORAL | ClonePair | GEMLI | Cons_ge2 / PS | TopExpr (`src->tgt`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Harmange E→M | 0.1154 | **0.1846** | 0.2106 | 0.1935 | 0.1010 | 1.60× | **0.3166** |
| Harmange M→E | 0.2615 | **0.3809** | 0.3842 | **0.3964** | 0.1787 | 1.46× | 0.3237 |
| Michaels T1→T2 | 0.0443 | **0.0569** | **0.0677** | 0.0635 | 0.0549 | 1.28× | 0.0498 |
| Weinreb 4.0→6.0 | 0.0546 | **0.1223** | 0.1109 | 0.1049 | 0.1052 | 2.24× | 0.0705 |
| Weinreb 6.0→4.0 | 0.0375 | **0.1648** | **0.1765** | 0.1426 | 0.0806 | 4.39× | 0.1395 |
| Bandler E13→E14 | 0.0734 | **0.1051** | **0.1175** | 0.0820 | 0.1063 | 1.43× | 0.1086 |
| Bandler E14→E13 | 0.0325 | **0.1093** | **0.1226** | 0.1130 | 0.0813 | 3.36× | 0.0994 |

Two consistent patterns emerge at G = 200 under 0% clone overlap:
1. **`Cons_ge2` beats `Power-Seek` everywhere:** In **7/7** group-level transfers (fold-change **1.28×–4.39×**) and **9/9** within-state 25 × 4 transfers (`exp5c_within_state_genesets.py`, fold-change **1.20×–3.11×**; see Appendix §8C).
2. **`Cons_ge2` is not the peak clustering selector:** At least one individual barcoded method (`CORAL` or `ClonePair`) outperforms `Cons_ge2` in **6/7** group-level transfers (the sole exception is `Weinreb 4.0->6.0`) and **8/9** within-state transfers (again, only `Weinreb 4.0->6.0 | Undifferentiated` favors `Cons_ge2`, `0.1801` vs. `CORAL` `0.1634`). Within-group clone-disjoint train/test splits (`exp5b`, `exp5c`) confirm the same ordering: `CORAL_OOS_200` outperforms `PS_OOS_200` in **6/6** group-level and **6/6** within-state cohorts.

Thus, while consensus lists may offer cross-method robustness for downstream biological interpretation (such as promoter-feature or perturbation analyses), they should not be assumed to maximize lineage-clustering ARI over single barcoded selectors.

---

## 4. Dissecting the `TopExpr` Baseline via Binomial UMI Thinning

A striking result in Harmange WM989 is the strength of `TopExpr`—the 200 genes with the highest mean normalized expression. Three sequential controls (`exp5b`, `exp5c`, `exp5d`, `exp5e`) dissect why this happens:

1. **Not a transductive artifact (`exp5b`):** When `TopExpr` is chosen strictly inductively from the source group (`TopExpr_src->tgt`), top-200 gene overlap with the target group is **84.0%–89.5%** across all seven pairs (and **86.2%–97.2%** in within-group train/test splits), preserving high ARI (`0.3166` on `Harmange E->M`, vs. `0.3404` transductive).
2. **Not merely cell-state composition (`exp5c`):** Restricting evaluation to a single annotated transcriptional state (25 × 4 clones) still yields strong inductive `TopExpr_src->tgt` ARI in Harmange: **`0.4235`** in `E->M | nres` and **`0.4751`** in `E->M | primed` (exceeding `Cons_ge2`, `CORAL`, and `ClonePair`). Removing ribosomal and mitochondrial genes (`Top_noRiboMT`, `exp5d`) reduces Harmange ARI only modestly (`0.4235` → `0.3846` in `E->M | nres`, `0.4751` → `0.4091` in `E->M | primed`) and slightly increases ARI in Weinreb (`0.1168` → `0.1198`) and Bandler (`0.1331` → `0.1392`).
3. **Detection/CV-matched background (`DetCVMatch`, `exp5d`) and binomial UMI thinning (`exp5e`):** Selecting 200 genes *outside* the top-200 ranked by expression that match `Top_1-200` on detection rate and coefficient of variation (`DetCVMatch`) already achieves `0.2765`–`0.3527` ARI in Harmange (2–3× `Power-Seek`), despite having ~6.5× lower mean UMI count. To separate gene identity from count depth / Poisson shot noise directly, `exp5e_binomial_thinning.py` holds the **exact same `Top_1-200` genes fixed** and binomially thins their raw integer UMI counts down to the `DetCVMatch` mean UMI level (3 clone seeds × 3 thinning draws = 9 runs per cohort):

| Transfer (`src->tgt`) | Target State | `Top_1-200` (Raw UMI) | `Thin_1to1` (Gene-wise) | `Thin_global` (Global) | `DetCVMatch` (Raw UMI) | `Thin_global` Gap Closed (Residual) | `Thin_1to1` Gap Closed (Residual) |
|---|---|---:|---:|---:|---:|---:|---:|
| Harmange E→M | `nres` | 0.4235 (135.9) | 0.2914 (20.6) | 0.2075 (19.9) | 0.3029 (19.9) | **179.1%** (-0.0954) | **109.5%** (-0.0115) |
| Harmange E→M | `primed` | 0.4751 (107.3) | 0.3834 (15.9) | 0.3162 (15.7) | 0.3527 (14.6) | **129.8%** (-0.0365) | **74.9%** (+0.0307) |
| Harmange M→E | `nres` | 0.3346 (217.6) | 0.3357 (32.5) | 0.2800 (32.5) | 0.2765 (33.2) | **94.0%** (+0.0035) | **-1.9%** (+0.0592) |
| Harmange M→E | `primed` | 0.3628 (194.2) | 0.2621 (31.3) | 0.2381 (29.0) | 0.3408 (35.8) | **566.8%** (-0.1027) | **457.7%** (-0.0787) |
| Weinreb 4.0→6.0 | `Undiff.` | 0.0995 (5.4) | 0.0563 (1.3) | 0.0501 (1.3) | 0.0493 (1.4) | **98.4%** (+0.0008) | **86.1%** (+0.0070) |
| Bandler E13→E14 | `tx_state_0` | 0.1331 (6.5) | 0.1056 (1.8) | 0.0850 (1.8) | 0.0890 (1.6) | **109.1%** (-0.0040) | **62.4%** (+0.0166) |

*Note on table metrics:* Gap closure is (Top - Thin) / (Top - DetCVMatch); residual is Thin - DetCVMatch (negative values indicate that thinned `Top_1-200` fell *below* `DetCVMatch`, producing >100% closure). In `Harmange M->E | primed`, the small baseline gap (`0.0220`) inflates relative percentages, so raw residuals (`-0.0787` and `-0.1027`) should be read alongside percentages. Also note that `Weinreb 4.0->6.0 | Undifferentiated` baseline ARI shifts from `0.1168`/`0.0612` in `exp5d` (normalized from `expm1(X)`) to `0.0995`/`0.0493` in `exp5e` (reconstructed integer counts `rint(expm1(X) * total_counts / 10000)` divided by cell library size); therefore, `exp5e` thinned values are compared strictly against `exp5e` baselines.

**Interpretation:** Under global thinning (`Thin_global`), holding gene identity 100% fixed closes **94.0%–100%+** of the `Top_1-200` vs. `DetCVMatch` gap in **6/6** cohorts (falling below `DetCVMatch` in 4/6 cohorts, which also shows that uniform global thinning slightly over-degrades per-gene SNR relative to CV-matched genes). Under gene-wise 1-to-1 thinning (`Thin_1to1`), **62.4%–100%+** of the gap closes in **5/6** cohorts, leaving a `+0.0592` residual only in `Harmange M->E | nres`. These controls indicate that the extra clustering performance of `Top_1-200` over `DetCVMatch` is predominantly driven by **UMI count depth / lower Poisson shot noise**, whereas in **Weinreb** (`Cons_ge2 = 0.1801`, `CORAL = 0.1634` vs. `TopExpr = 0.1168`) and **Bandler** (`CORAL = 0.1668`, `Cons_ge2 = 0.1476` vs. `TopExpr = 0.1331`), barcoded memory genes retain a clear margin above high-SNR expression baselines.

---

## 5. Practical Recommendations for PERM and Label-Free Lineage Benchmarks

1. **Include `TopExpr` and `DetCVMatch` (high-SNR) baselines:** Especially in deeply sequenced clonal systems such as WM989, reporting `Power-Seek` or barcoded selectors alongside expression-matched and detection/CV-matched baselines prevents attributing Poisson SNR advantages to specific memory-gene selection algorithms.
2. **Evaluate clone-disjoint, clone-size-equalized, and within-state regimes:** Pairing raw full-dataset ARI with equalized (40 × 5 / 25 × 4), within-state, and 0%-clone-overlap transfer tests separates singleton dilution (Bandler) and in-sample optimism from genuine clonal signal.
3. **Add a state-axis false-positive check when using α or ρ_KS,rank:** Because high α and strongly negative ρ_KS,rank can arise from differentiation trajectories even within coarse cell-type labels (as seen in Michaels hPSC progenitors), barcode-free quality thresholds should be accompanied by differentiation/state-axis sensitivity checks before applying spectral clustering to unbarcoded datasets.

---

## 6. Explicit Limitations and Untested Aspects

- **Partial code archive:** Only `exp5b`–`exp5e` (covering Appendix §8) are archived here; scripts for Appendix §§3–6 (Experiments 1–4) are not included, and raw PERM `.h5ad` / CSV files are not redistributed (source DOI: `10.5281/zenodo.24590499`).
- **Post-thinning normalization (`exp5e`):** Thinned counts are divided by each cell's *original* library size rather than re-normalizing total library size post-thinning; post-thinning library re-normalization was not tested.
- **Large-cohort subsampling:** For the four groups exceeding 4,500 cells (`Harmange M`, `Weinreb 4.0`, `Weinreb 6.0`, `Bandler E14`), α_full was computed on all cells, whereas N × N Laplacian spectral clustering in Experiment 1 used clone-intact ~3,000-cell subsamples due to memory limits (7.8 GB RAM).
- **Unstratified molecular covariates:** PERM `Suppl_Data_S1_gene_features.csv` provides dataset-level summary effect sizes (e.g., CpG-depleted promoter enrichment `prom500_cpg_oe` z = -14.0 to -23.3) rather than a gene-level mRNA half-life table, so gene-level half-life stratification was not tested.
- **Untested cohort & small-n diagnostics:** Binomial thinning was not run on Michaels cell states. Cohort-level rank correlations (n = 6, 7, 9) have low statistical power and are reported strictly as descriptive diagnostics.

---

## 7. Primary References

1. Ghosh, S., Adiga, R. S., Raju, A., & Chakrabarti, S. (2026). *Heritable memory genes allow reconstructing cell-division lineages from a single snapshot scRNA-seq dataset*. bioRxiv. DOI: `10.64898/2026.12.05.771560` (https://doi.org/10.64898/2026.12.05.771560).
2. Büschel, I. A., Nahrstedt, V., Kuznets-Speck, B., Marr, C., & Goyal, Y. (2026). *Memory genes respond strongly to genetic perturbations and have CpG-depleted promoters*. bioRxiv. DOI: `10.64898/2026.11.28.769752` (https://doi.org/10.64898/2026.11.28.769752).
3. Büschel, I. A., Nahrstedt, V., Kuznets-Speck, B., Marr, C., & Goyal, Y. (2026). *Memory genes respond strongly to genetic perturbations and have CpG-depleted promoters* [Dataset, v0]. Zenodo. DOI: `10.5281/zenodo.24590499` (https://doi.org/10.5281/zenodo.24590499). Code repository: https://github.com/marrlab/PERM (MIT License).
4. Harmange, G., Reyes Hueros, R. A., Schaff, D. L., et al. (2023). *Disrupting cellular memory to overcome drug resistance*. Nature Communications, 14(1), 7130. DOI: `10.1038/s41467-023-41811-8`.
5. Michaels, Y. S., Major, M. C., Bonham-Carter, B., et al. (2024). *Tracking the gene expression programs and clonal relationships that underlie mast, myeloid, and T lineage specification from stem cells*. Cell Systems, 15(12), 1245–1263.e10. DOI: `10.1016/j.cels.2024.11.001`.
6. Weinreb, C., Rodriguez-Fraticelli, A., Camargo, F. D., & Klein, A. M. (2020). *Lineage tracing on transcriptional landscapes links state to fate during differentiation*. Science, 367(6479), eaaw3381. DOI: `10.1126/science.aaw3381`.
7. Bandler, R. C., Vitali, I., Delgado, R. N., et al. (2022). *Single-cell delineation of lineage and genetic identity in the mouse brain*. Nature, 601(7893), 404–409. DOI: `10.1038/s41586-021-04237-0`.

---

## 8. AI Assistance Disclosure and Terms of Use

Large language models assisted with designing the diagnostic analyses, writing and auditing the Python scripts (`exp5b`–`exp5e`), verifying summary arithmetic, and drafting/editing this English commentary and the appended report. All numerical values were checked directly against recorded script outputs and primary bibliographic APIs; final scientific responsibility rests solely with the author (Alp Albayrak). In accordance with Zenodo Terms of Use v1.3, this deposit is released exclusively for civilian, non-military open-science research purposes.
