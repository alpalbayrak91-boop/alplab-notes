# Appendix: Full Benchmark Report — Independent Evaluation of Power-TRACE on the PERM Four-Tissue Barcoded Benchmark

**Date:** 2026-12-25  
**Author:** Alp Albayrak (Independent Researcher, Istanbul, Turkey; ORCID: `0009-0008-9737-4477`)  
**Primary Sources:**
- Ghosh, S., Adiga, R. S., Raju, A., & Chakrabarti, S. (2026-12-08). *Heritable memory genes allow reconstructing cell-division lineages from a single snapshot scRNA-seq dataset*. bioRxiv `10.64898/2026.12.05.771560` (Power-TRACE).
- Büschel, I. A., Nahrstedt, V., Kuznets-Speck, B., Marr, C., & Goyal, Y. (2026-11-29). *Memory genes respond strongly to genetic perturbations and have CpG-depleted promoters*. bioRxiv `10.64898/2026.11.28.769752` + Zenodo `10.5281/zenodo.24590499` + `https://github.com/marrlab/PERM` (4 tissues/species, 9 experimental groups, 47,026 barcoded cells total / 39,470 cells in clones of size ≥ 2).

> **Note:** This appendix provides the complete benchmark tables and experimental details (Experiments 1–5) underlying `powertrace_perm_methodological_note.md`. The preserved Python scripts archived in this deposit (`exp5b_topexpr_split.py`, `exp5c_within_state_genesets.py`, `exp5d_topexpr_mechanism.py`, `exp5e_binomial_thinning.py`) correspond to Section 8 (Experiment 5 controls).

---

## 1. Executive Summary of Findings

The Power-TRACE algorithm (power-law exponent α of the cell–cell covariance eigenspectrum, normalized graph-Laplacian spectral clustering, and two barcode-free quality metrics) was evaluated directly across the four independent lineage-barcoded datasets curated in PERM (Harmange WM989 human melanoma, Michaels hPSC T/myeloid/mast progenitors, Weinreb mouse HSPC, and Bandler *in vivo* mouse forebrain neurons and glia).

1. **In raw data, the α–ARI relationship breaks down through two distinct mechanisms:** Across nine raw groups, the correlation between α_full and best Power-TRACE ARI is non-significant (Spearman ρ = +0.367, p = 0.332; Pearson r = +0.038, p = 0.922). Two separate factors explain this:
   - **Clone-size / singleton dilution (*Bandler*):** In *in vivo* mouse forebrain, roughly half of barcoded cells are singletons, depressing raw ARI to `0.0114`–`0.0188`. When clone size is equalized identically across tissues (M = 40 clones × s = 5 cells = 200 cells, 5 seeds), `Bandler E13` jumps **6.68×** (`0.1256`) and `Bandler E14` jumps **9.18×** (`0.1047`), outperforming PCA+k-means by ~46%. Within a single transcriptional state of `Bandler E14` (`tx_state_0`, 25 × 4 clones), Power-TRACE achieves ARI = **`0.1776`** (PCA = `0.0783`, **2.27×**), capturing within-state clonal structure in *in vivo* developing forebrain.
   - **Cell-state / differentiation false-positive regime (*Michaels*):** Outside WM989, the sharpest structural deviation occurs in Michaels (hPSC progenitors). In the equalized 40 × 5 test, `Michaels T2` yields the **highest α = 0.406 ± 0.019** and **strongest negative ρ_KS,rank = -0.209** among all 7 cohorts, yet the **lowest Power-TRACE ARI (`0.0603 ± 0.0177`)** (below Weinreb 4.0 and 6.0). This persists within annotated cell types (`Myeloid Progenitors`: α = 0.440, ρ_KS = -0.307 → 25 × 4 ARI = 0.0384; `Progenitor T Cells`: α = 0.366 → ARI = 0.0160). Excluding `Michaels T2`, both α (ρ = +0.943, p = 0.0048) and ρ_KS,rank (ρ = -0.943, p = 0.0048) nearly perfectly rank-order ARI across the remaining n = 6 equalized cohorts.
2. **Consistent advantage over Power-Seek in clone-disjoint transfer, though consensus is not peak ARI; UMI depth / Poisson SNR drives most of the WM989 `TopExpr` premium:** At exact gene count (G = 200) and **0% clone overlap** (§8A, 7 directions), PERM consensus genes (`Cons_ge2`) outperform `Power-Seek` in **7/7 group-level directions (1.28×–4.39×)** and **9/9 within-state 25 × 4 directions** (§8C); however, at least one single barcoded method (`CORAL` or `ClonePair`) outperforms `Cons_ge2` in **6/7** group-level and **8/9** within-state directions. When `TopExpr` is selected strictly from the source group (`TopExpr_src->tgt`, top-200 overlap 84.0–89.5%), `Harmange E->M` still yields within-state ARI of **`0.4235`** (`M/nres`) and **`0.4751`** (`M/primed`), ruling out `nres`/`primed` state mixing as the sole explanation (§8C). Mechanism and binomial-thinning controls (§8D) separate two layers: (i) random genes outside the top-200 matched on detection rate and CV (`DetCVMatch`) already provide a strong baseline in Harmange (`0.2765`–`0.3527`, 2–3× `PS`); (ii) **holding the exact same `Top_1-200` genes fixed and binomially thinning raw integer UMI counts to `DetCVMatch` depth**, global thinning (`Thin_global`) closes **94.0%–100%+** of the `Top_1-200` vs. `DetCVMatch` gap in **6/6 cohorts** (gene-wise `Thin_1to1` closes **62.4%–100%+** in **5/6 cohorts**, with a `+0.0592` residual in `Harmange M->E | nres`). In `Weinreb` and `Bandler` within-state transfers, barcoded/consensus memory genes clearly outperform both `DetCVMatch` and `TopExpr_src->tgt`.
3. **Both barcode-free quality metrics predict true clone separation (`KS_true`) and Power-Seek–barcode overlap, but are insufficient alone for ARI in differentiating tissues:**
   - Across 9 raw groups, α_cl and ρ_KS,rank strongly predict true intra-clone correlation separation (KS_true; α_cl: Pearson r = +0.929, p = 0.0003; ρ_KS,rank: Pearson r = -0.930, p = 0.0003).
   - α_full predicts `Power-Seek` top-300 hit rate against barcoded methods (`ps_hit_rate`, Spearman ρ = +0.717, p = 0.0298) and Jaccard overlap (ρ = +0.700, p = 0.0358), but does not predict 3- or 4-method consensus counts (`n_cons_ge3`, `n_cons_all4`, p > 0.40).
   - In unbarcoded or differentiating datasets, high α and strongly negative ρ_KS,rank can give **false positives** driven by continuous differentiation/cell-state axes (`Michaels T1`: α = 0.724, ρ_KS = -0.737, yet ARI = 0.0259).

---

## 2. Methods and Implementation Verification

- **Data:** Retrieved from Zenodo `10.5281/zenodo.24590499` (`lineage_datasets.zip`: `Harmange.h5ad`, `Michaels.h5ad`, `Weinreb.h5ad`, `Bandler.h5ad`; plus `Suppl_Data_S1`, `S3`, `S6` [87,731 per-method rows], and `S7` [3,764 consensus rows]).
- **Preprocessing and Power-TRACE implementation:** Reproduced `build_powerseek_input` from `marrlab/PERM/src/memory_genes/utils.py` on sparse matrices (per-cell total-count normalization, `min_cells` filter, 1.5 × IQR outlier filtering on nonzero log-expression 9th–91st percentiles, top 3,000 genes by CV, per-gene z-scoring). Cell covariance C_S = X_S X_S^T / n_g, distance R_{ij} = 1 - min(1, (C_S)_{ij}), Gaussian kernel A_{ij} = exp(-R_{ij}^2 / (2σ^2)) (σ = median(R)), normalized graph Laplacian L = I - D^{-1/2} A D^{-1/2}, and k-means on row-normalized smallest K nonzero eigenvectors.
- **Verification:** Reproduced the published WM989 ARI range (~0.27–0.30) and α behavior on `Harmange E` (difference between `exp(-R^2/(2*sigma^2))` and `exp(-R^2/sigma^2)` < 0.012 ARI). The first-order perturbation Power-Seek approximation Σ_{j=1..n} λ_j v_{g,j}^2 was verified against PERM `S6` leave-one-gene-out δ_g scores (`Harmange E`, n = 500: Pearson r = 0.955, Spearman ρ = 0.898); a second ρ_KS,rank was also computed on full `S6` top-500 rankings.
- **Scale note:** In four groups exceeding 4,500 cells (`Harmange M` 5,774; `Weinreb 4.0` 6,121; `Weinreb 6.0` 15,978; `Bandler E14` 8,023), α_full was computed on all cells, while N × N Laplacian spectral clustering ran on clone-intact ~3,000-cell random subsamples due to memory limits (7.8 GB RAM), with α_cl reported separately.

---

## 3. Experiment 1: Four-Tissue / Nine-Group Raw Benchmark

| Dataset | Group | N_full (N_cl) | Singleton Frac. | α_full (α_cl) | KS_true | PT Best ARI (K) | PT K* ARI (K*) | PCA Best ARI | ρ_KS,all | PS→Barcode Hit |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Harmange | E | 2,226 (2,226) | 0.000 | 0.597 (0.597) | 0.607 | **0.2677** (60) | 0.2509 (40) | 0.1707 | -0.576 | 0.287 |
| Harmange | M | 5,774 (2,984) | 0.000 | 0.350 (0.365) | 0.414 | **0.2057** (40) | 0.2057 (40) | 0.0890 | -0.215 | 0.330 |
| Michaels | T1 | 2,180 (2,180) | 0.094 | **0.724** (0.724) | **0.611** | 0.0259 (300) | 0.0152 (40) | **0.0285** | **-0.737** | 0.453 |
| Michaels | T2 | 1,768 (1,768) | 0.096 | 0.469 (0.469) | 0.360 | 0.0205 (60) | 0.0205 (60) | 0.0197 | -0.241 | 0.547 |
| Weinreb | 2.0 | 2,809 (2,809) | 0.271 | 0.188 (0.188) | 0.272 | 0.0065 (300) | 0.0065 (300) | 0.0055 | +0.042 | 0.167 |
| Weinreb | 4.0 | 6,121 (3,000) | 0.134 | 0.258 (0.247) | 0.224 | 0.0085 (60) | 0.0058 (300) | 0.0073 | -0.088 | 0.353 |
| Weinreb | 6.0 | 15,978 (2,990) | 0.030 | 0.220 (0.196) | 0.188 | 0.0237 (60) | 0.0047 (300) | 0.0233 | +0.004 | 0.133 |
| Bandler | E13 | 2,147 (2,147) | 0.532 | 0.429 (0.429) | 0.413 | 0.0188 (100) | 0.0188 (100) | 0.0118 | -0.235 | 0.440 |
| Bandler | E14 | 8,023 (3,000) | 0.495 | **1.053** (0.436) | 0.345 | 0.0114 (300) | 0.0085 (200) | 0.0045 | -0.335 | 0.463 |

- `Harmange M` achieves ARI = `0.2057` (2.31× PCA `0.0890`) despite α = 0.350 being close to Power-TRACE's heuristic ~0.3 threshold.
- `Michaels T1` exhibits higher α = 0.724, KS_true = 0.611, and ρ_KS = -0.737 than WM989, yet trails plain PCA (`0.0259` vs. `0.0285`).

---

## 4. Experiment 2: Clone-Size Equalization (40 × 5) and Cell-State Stratification

### 4A. Exact Clone-Size-Matched Evaluation (M = 40 clones × s = 5 cells = 200 cells, 5-seed mean)

| Dataset | Group | Eligible Clones (≥ 5) | α (mean ± SD) | KS_true | PT ARI (K=40) | PT Best ARI | PCA ARI (K=40) | ρ_KS,rank | Clone–State NMI |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Harmange | E | 125 | 0.387 ± 0.027 | 0.640 | **0.3260 ± 0.0237** | 0.3430 | 0.1250 | -0.148 | 0.200 |
| Harmange | M | 203 | 0.361 ± 0.012 | 0.513 | **0.1659 ± 0.0423** | 0.1795 | 0.0833 | -0.136 | 0.162 |
| Bandler | E13 | 43 | 0.365 ± 0.005 | 0.329 | **0.1256 ± 0.0189** | 0.1332 | 0.0860 | -0.097 | — |
| Bandler | E14 | 147 | 0.305 ± 0.021 | 0.323 | **0.1047 ± 0.0419** | 0.1159 | 0.0718 | -0.120 | — |
| Weinreb | 6.0 | 1,144 | 0.278 ± 0.096 | 0.376 | 0.0771 ± 0.0090 | 0.0971 | 0.0693 | -0.085 | 0.378 |
| Weinreb | 4.0 | 260 | 0.227 ± 0.023 | 0.323 | 0.0746 ± 0.0092 | 0.0907 | 0.0420 | -0.084 | 0.218 |
| **Michaels** | **T2** | **87** | **0.406 ± 0.019** | **0.325** | **0.0603 ± 0.0177** | **0.0674** | **0.0493** | **-0.209** | **0.272** |

- Across all n = 7 cohorts: α vs. ARI (K=40) Spearman ρ = +0.214 (p = 0.6445); ρ_KS,rank vs. ARI Spearman ρ = -0.214 (p = 0.6445).
- Excluding `Michaels T2` (n = 6, post-hoc sensitivity diagnostic): α vs. ARI Spearman ρ = **+0.943** (p = 0.0048); ρ_KS,rank vs. ARI Spearman ρ = **-0.943** (p = 0.0048).

### 4B. Within-State Equalized (25 × 4) Evaluation

- **Harmange WM989 (within-state):** `E/nres` (25 × 4 PT = `0.2733`, PCA = `0.1198`), `E/primed` (`0.2843` vs. `0.0661`, 4.30×), `M/nres` (`0.1567` vs. `0.0866`), `M/primed` (`0.1741` vs. `0.0521`).
- **Bandler E14 (within transcriptional state):** `tx_state_0` (25 × 4 PT = **`0.1776`** vs. PCA = `0.0783`, 2.27×).
- **Michaels T2 (within cell type):** `Myeloid Progenitors` (α = 0.440, ρ_KS = -0.307 → 25 × 4 PT = **`0.0384`**), `Progenitor T Cells` (α = 0.366 → 25 × 4 PT = **`0.0160`**).
- **Weinreb 6.0 (within cell type):** `Undifferentiated` (`0.0926`), `Monocyte` (`0.0573`), `Neutrophil` (`0.0510`), `Baso` (`0.0579`), consistent with low α (`0.17`–`0.24`).

---

## 5. Experiment 3: Exploratory Gene-Set Ablation (In-Sample Variable G)

Equalized 40 × 5 cohorts (3-seed mean, K=40 Power-TRACE ARI; note: in these initial 231 runs, `S7` lists were derived from the full group and gene counts varied—`Cons_ge2` 240–317, `PS_300` 245–300, `Cons_ge3` 57–129; exact G=200 and clone-disjoint out-of-sample controls are in §8):

| Dataset | Group | All_CV3000 | PS_300 | **Cons_ge2** | Cons_ge3 | Cons_noPS | CORAL_300 | GEMLI_300 | ClonePair_300 | TopExpr_300 | ExprMatch_Cons | ExprMatch_PS |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Harmange | E | 0.3370 | 0.2542 | **0.4415** | 0.1568 | 0.3769 | 0.4649 | 0.2141 | **0.4771** | 0.4035 | 0.1664 | 0.0859 |
| Harmange | M | 0.1406 | 0.0501 | **0.2618** | 0.0696 | 0.2606 | 0.3009 | 0.1227 | 0.2482 | **0.3546** | 0.1400 | 0.0286 |
| Michaels | T2 | 0.0685 | 0.0612 | **0.0802** | 0.0416 | 0.0475 | 0.0640 | 0.0414 | 0.0664 | 0.0716 | 0.0354 | 0.0226 |
| Weinreb | 4.0 | 0.0634 | 0.0616 | **0.1536** | 0.0982 | 0.1189 | 0.1516 | 0.0803 | 0.1488 | 0.0623 | 0.0243 | 0.0121 |
| Weinreb | 6.0 | 0.0744 | 0.0476 | **0.1075** | 0.0986 | 0.1166 | 0.1303 | 0.0623 | 0.1097 | 0.0920 | 0.0226 | 0.0046 |
| Bandler | E13 | 0.1318 | 0.1238 | **0.1375** | 0.0824 | 0.1145 | 0.1373 | 0.1260 | **0.1574** | 0.0981 | 0.0587 | 0.0678 |
| Bandler | E14 | 0.1215 | 0.0314 | **0.1538** | 0.0673 | 0.1396 | **0.1560** | 0.1097 | 0.1342 | 0.1075 | 0.0547 | 0.0192 |

- **mRNA half-life limitation:** `Suppl_Data_S1_gene_features.csv` in Zenodo `24590499` contains dataset-level summary effect sizes only (e.g., `prom500_cpg_oe` z = -14.0 to -23.3), without a gene-level mRNA half-life matrix; gene-level half-life stratification was not tested.

---

## 6. Experiment 4: Predictive Power Summary of Barcode-Free Quality Metrics

| Predictor (Barcode-Free) | Target (Barcoded Reference) | Scope | Spearman ρ (p) | Pearson r (p) | Interpretation |
|---|---|---|---:|---:|---|
| α_cl | Intra-clone separation KS_true | 9 raw groups | +0.800 (0.0096) | +0.929 (0.0003) | Strong |
| ρ_KS,rank (all genes) | Intra-clone separation KS_true | 9 raw groups | -0.783 (0.0125) | -0.930 (0.0003) | Strong |
| α_full | Power-Seek→Barcode hit rate | 9 raw groups | +0.717 (0.0298) | +0.603 (0.0854) | Significant (rank) |
| α_full | Raw PT Best ARI | 9 raw groups | +0.367 (0.3317) | +0.038 (0.9224) | Weak / NS |
| α | Equalized 40 × 5 ARI (all 7) | 7 cohorts | +0.214 (0.6445) | +0.443 (0.3193) | Disrupted by Michaels |
| α / ρ_KS,rank | Equalized 40 × 5 ARI (excl. Michaels) | 6 cohorts | ± 0.943 (0.0048) | +0.762 / -0.842 | Strong (exploratory) |
| α_full / ρ_KS,rank | PERM 4-method consensus count (`n_cons_all4`) | 9 raw groups | +0.251 / -0.318 (p>0.40) | — | NS |

---

## 7. Preserved Scripts and Untested Open Points

- **Preserved scripts in this Zenodo deposit:**
  - `exp5b_topexpr_split.py` — inductive (`TopExpr_src->tgt`, `TopExpr_train`) vs. transductive (`TopExpr_tgt`, `TopExpr_test`) comparison (§8A/§8B).
  - `exp5c_within_state_genesets.py` — within-state (25 × 4) cross-group and clone-disjoint train/test comparisons (§8C).
  - `exp5d_topexpr_mechanism.py` — `DetCVMatch`, `Top_noRiboMT`, and consecutive expression bands (§8D).
  - `exp5e_binomial_thinning.py` — raw integer UMI binomial thinning (`Thin_1to1`, `Thin_global`) on fixed `Top_1-200` genes (§8D).
- **Untested open points:**
  1. Re-normalizing cell library size after binomial thinning (`exp5e` divides thinned counts by the original cell library size).
  2. Gene-level mRNA half-life and CpG-promoter stratification (requires external gene-level annotation tables not present in Zenodo `24590499`).
  3. Binomial thinning on `Michaels` cell states; full-matrix N × N spectral clustering without subsampling on `Weinreb 6.0` (15,978 cells) and `Bandler E14` (8,023 cells).
  4. Cross-tissue transfer (`Weinreb <-> Bandler`, and mouse ↔ human via ortholog mapping).

---

## 8. Experiment 5: Exact Gene Count (G=200 and G=55), Clone-Disjoint Selection/Test, Inductive vs. Transductive `TopExpr`, Within-State, and Binomial Thinning Controls

### 8A. Cross-Group 0%-Clone-Overlap Transfer (PERM `S6`/`S7`, exact G=200, 3 seeds)

Top-200 genes selected in `src` were evaluated in `tgt` after completely removing shared clones (`Harmange E<->M`: 0 shared; `Bandler E13<->E14`: 0 shared; `Michaels T1->T2`: 270 shared removed; `Weinreb 4.0<->6.0`: 1,980 shared removed) on disjoint 40 × 5 (`Weinreb 6.0->4.0`: 35 × 5) clones:

| Transfer (`src->tgt`) | PS (OOS) | **Cons_ge2 (OOS)** | CORAL (OOS) | ClonePair (OOS) | GEMLI (OOS) | Cons_ge2 (In-Sample) | TopExpr_src→tgt (OOS) | TopExpr_tgt (Transd.) | TopExpr Overlap |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Harmange E→M | 0.1154 | **0.1846** | 0.2106 | 0.1935 | 0.1010 | 0.2607 | **0.3166** | 0.3404 | 86.2% |
| Harmange M→E | 0.2615 | **0.3809** | 0.3842 | 0.3964 | 0.1787 | 0.3730 | 0.3237 | 0.3544 | 84.0% |
| Michaels T1→T2 | 0.0443 | **0.0569** | 0.0677 | 0.0635 | 0.0549 | 0.0383 | 0.0498 | 0.0473 | 89.5% |
| Weinreb 4.0→6.0 | 0.0546 | **0.1223** | 0.1109 | 0.1049 | 0.1052 | 0.0923 | 0.0705 | 0.0799 | 85.7% |
| Weinreb 6.0→4.0 | 0.0375 | **0.1648** | 0.1765 | 0.1426 | 0.0806 | 0.1786 | 0.1395 | 0.1106 | 87.8% |
| Bandler E13→E14 | 0.0734 | **0.1051** | 0.1175 | 0.0820 | 0.1063 | 0.1171 | 0.1086 | 0.0921 | 85.0% |
| Bandler E14→E13 | 0.0325 | **0.1093** | 0.1226 | 0.1130 | 0.0813 | 0.1218 | 0.0994 | 0.0916 | 86.3% |

### 8B. Within-Group Clone-Disjoint Train/Test Split (exact G=200, 3 seeds)

Forty test clones (≥ 5 cells) were held out completely; `CORAL` (ω²), analytical `Power-Seek`, and `TopExpr_train (OOS)` were computed solely on training clones, with `TopExpr_test (Transd.)` shown for comparison:

| Cohort | PS_OOS_200 | CORAL_OOS_200 | Cons(C+P)_OOS_200 | TopExpr_train (OOS) | TopExpr_test (Transd.) | TopExpr Overlap |
|---|---:|---:|---:|---:|---:|---:|
| Harmange E | 0.1433 | **0.3777** | 0.2255 | 0.3691 | 0.3544 | 96.3% |
| Harmange M | 0.0345 | 0.2813 | 0.1717 | 0.3158 | **0.3164** | 97.2% |
| Michaels T2 | 0.0331 | 0.0410 | 0.0302 | 0.0498 | **0.0559** | 96.3% |
| Weinreb 4.0 | 0.0403 | **0.1585** | 0.0986 | 0.0549 | 0.0662 | 94.0% |
| Weinreb 6.0 | 0.0227 | **0.1418** | 0.0928 | 0.0975 | 0.0849 | 93.8% |
| Bandler E14 | 0.0190 | **0.1076** | 0.0736 | 0.1045 | 0.0958 | 86.2% |

### 8C. Within-State (25 × 4) Clone-Disjoint Evaluation (`exp5c_within_state_genesets.py`)

**Cross-group transfer (within a single cell state, 25 × 4, exact G=200, 3 seeds):**

| Transfer (`src->tgt`) | Target State | All_CV3000 | PS (OOS) | Cons_ge2 (OOS) | CORAL (OOS) | ClonePair (OOS) | TopExpr_src→tgt (OOS) | TopExpr_tgt_st (Transd.) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Harmange E→M | `nres` | 0.1559 | 0.1524 | 0.2938 | 0.2747 | 0.3250 | **0.4235** | 0.4236 |
| Harmange E→M | `primed` | 0.1446 | 0.1185 | 0.3690 | 0.4063 | 0.4046 | **0.4751** | 0.4364 |
| Harmange M→E | `nres` | 0.1827 | 0.1228 | 0.2382 | 0.2869 | 0.2801 | **0.3346** | 0.3553 |
| Harmange M→E | `primed` | 0.2614 | 0.4117 | 0.4930 | 0.4143 | **0.5204** | 0.3628 | 0.4045 |
| Michaels T1→T2 | `Progenitor T` | 0.0522 | 0.0441 | 0.0713 | 0.0559 | **0.0770** | 0.0460 | 0.0489 |
| Michaels T1→T2 | `Myeloid Prog.` | 0.0491 | 0.0363 | 0.0578 | **0.0776** | 0.0771 | 0.0357 | 0.0432 |
| Weinreb 4.0→6.0 | `Undifferentiated` | 0.1337 | 0.1019 | **0.1801** | 0.1634 | 0.1632 | 0.1168 | 0.1127 |
| Weinreb 4.0→6.0 | `Monocyte` | 0.0135 | 0.0246 | 0.0465 | **0.0653** | 0.0392 | 0.0436 | 0.0527 |
| Bandler E13→E14 | `tx_state_0` | 0.1274 | 0.1031 | 0.1476 | **0.1668** | 0.1557 | 0.1331 | 0.1317 |

**Within-group clone-disjoint train/test split (within a single cell state, 25 × 4, exact G=200, 3 seeds):**

| Cohort | State | PS_OOS | CORAL_OOS | Cons(C+P)_OOS | TopExpr_train_all (OOS) | TopExpr_train_st (OOS) | TopExpr_test_st (Transd.) |
|---|---|---:|---:|---:|---:|---:|---:|
| Harmange E | `nres` | 0.2419 | 0.2590 | 0.2414 | **0.3570** | — (train <50) | 0.3553 |
| Harmange E | `primed` | 0.2569 | **0.4576** | 0.2479 | 0.3604 | 0.3921 | 0.4045 |
| Harmange M | `nres` | 0.1859 | 0.3526 | 0.2534 | 0.3788 | **0.3953** | 0.3448 |
| Harmange M | `primed` | 0.1408 | **0.4718** | 0.1593 | 0.3712 | 0.4209 | 0.3849 |
| Weinreb 6.0 | `Undifferentiated` | 0.0307 | **0.1977** | 0.0272 | 0.1492 | 0.1141 | 0.0986 |
| Bandler E14 | `tx_state_0` | 0.0393 | **0.1551** | 0.0625 | 0.0976 | 0.1146 | 0.1202 |

### 8D. `TopExpr` Mechanism and Raw-UMI Binomial Thinning Controls (`exp5d` & `exp5e`, 25 × 4, OOS G=200, 3 seeds)

**Expression bands, ribosomal/MT exclusion, and detection/CV-matched genes outside top-200 (`exp5d_topexpr_mechanism.py`):**

| Transfer (`src->tgt`) | Target State | Top_1–200 | Top_noRiboMT | Top_201–400 | Top_401–600 | Rand_601–1200 | DetCVMatch (outside top-200) |
|---|---|---:|---:|---:|---:|---:|---:|
| Harmange E→M | `nres` | **0.4235** | 0.3846 | 0.3029 | 0.2466 | 0.2247 | 0.3029 (`det 0.996`, `cv 0.54`) |
| Harmange E→M | `primed` | **0.4751** | 0.4091 | 0.3870 | 0.2632 | 0.2035 | 0.3527 (`det 0.996`, `cv 0.54`) |
| Harmange M→E | `nres` | **0.3346** | 0.3151 | 0.3223 | 0.2786 | 0.2237 | 0.2765 (`det 0.998`, `cv 0.49`) |
| Harmange M→E | `primed` | **0.3628** | 0.3421 | 0.2632 | 0.2655 | 0.2143 | 0.3408 (`det 0.998`, `cv 0.49`) |
| Weinreb 4.0→6.0 | `Undifferentiated` | 0.1168 | **0.1198** | 0.0846 | 0.0750 | 0.0282 | 0.0612 (`det 0.560`, `cv 1.29`) |
| Bandler E13→E14 | `tx_state_0` | 0.1331 | **0.1392** | 0.1108 | 0.0873 | 0.0605 | 0.0890 (`det 0.828`, `cv 0.89`) |

**Raw integer UMI binomial thinning of fixed `Top_1-200` genes (`exp5e_binomial_thinning.py`, 3 clone seeds × 3 thinning draws = 9 runs):**

| Transfer (`src->tgt`) | Target State | Top_1–200 (Raw UMI) | Thin_1to1 (Gene-wise) | Thin_global (Global) | DetCVMatch (Raw UMI) |
|---|---|---:|---:|---:|---:|
| Harmange E→M | `nres` | 0.4235 (`135.9` UMI) | **0.2914** (`20.6` UMI) | **0.2075** (`19.9` UMI) | 0.3029 (`19.9` UMI) |
| Harmange E→M | `primed` | 0.4751 (`107.3` UMI) | **0.3834** (`15.9` UMI) | **0.3162** (`15.7` UMI) | 0.3527 (`14.6` UMI) |
| Harmange M→E | `nres` | 0.3346 (`217.6` UMI) | 0.3357 (`32.5` UMI) | **0.2800** (`32.5` UMI) | 0.2765 (`33.2` UMI) |
| Harmange M→E | `primed` | 0.3628 (`194.2` UMI) | **0.2621** (`31.3` UMI) | **0.2381** (`29.0` UMI) | 0.3408 (`35.8` UMI) |
| Weinreb 4.0→6.0 | `Undifferentiated` | 0.0995 (`5.4` UMI) | **0.0563** (`1.3` UMI) | **0.0501** (`1.3` UMI) | 0.0493 (`1.4` UMI) |
| Bandler E13→E14 | `tx_state_0` | 0.1331 (`6.5` UMI) | **0.1056** (`1.8` UMI) | **0.0850** (`1.8` UMI) | 0.0890 (`1.6` UMI) |
