# 2x2 (Default-Mapping x Uncertainty + Assigned Control) Experimental Protocol, Tobit Model Recovery, and Short Paper Draft for Regret Reversal

> **English Translation Note:** This is a complete English translation of the archived Turkish document [`zenodo/pismanlik_tersinmesi_2x2_protokol_tr.md`](zenodo/pismanlik_tersinmesi_2x2_protokol_tr.md), preserved byte-for-byte in `./zenodo/`.

**Version:** 1.0.0 (Pre-Frozen) · **Date:** 2026-12-25  
**Author:** Alp Albayrak (Independent Researcher, Istanbul, Turkiye)  
**Epistemic Status:** **PRE-FROZEN / NO HUMAN PARTICIPANT DATA** — This package contains only analytical and synthetic sufficiency findings, the pre-frozen 2x2 + assigned-control experimental protocol, a local browser dry-run application, and an executable Tobit model-recovery and analysis pipeline. No human participants have been recruited and no human data have been generated prior to ethics board (IRB) approval.  
**AI Usage Disclosure:** Theoretical derivations, simulation/analysis code, the local browser dry-run tool, and the protocol/draft text were prepared with assistance from large language models; scope, verification, and editorial responsibility rest with Alp Albayrak.  
**Original Package Files (`./zenodo/`):** `pismanlik_tersinmesi_2x2_protokol_tr.md`, `katilimci_materyalleri_tr.md`, `pismanlik_2x2_analiz.py`, `deney_dry_run.html`, `run_dry_run_check.py`, `zenodo_metadata.json`, `SHA256SUMS.txt`

## 1. Theoretical Background and Literature (Verified DOIs)

The action/inaction temporal regret reversal (Gilovich & Medvec, 1994, DOI: `10.1037/0022-3514.67.3.357`; 1995, DOI: `10.1037/0033-295X.102.2.379`) shows small or context-sensitive effects in recent large-scale replications (Yeung & Feldman, 2022, DOI: `10.1525/collabra.37122`, $N=988$, S4 $V=0.17$; Richardson & Gilovich, 2023, DOI: `10.1098/rsos.221574`, $N=2,600$, $w=0.065$). Foundational related studies include Kahneman & Tversky (1982, DOI: `10.1038/scientificamerican0182-160`), Ritov & Baron (1990, DOI: `10.1002/bdm.3960030404`; 1992, DOI: `10.1007/bf00208786`; 1995, DOI: `10.1006/obhd.1995.1094`), Ordonez & Connolly (2000, DOI: `10.1006/obhd.1999.2834`), Byrne & McEleney (2000, DOI: `10.1037/0278-7393.26.5.1318`), Morrison & Roese (2011, DOI: `10.1177/1948550611401756`), Feldman & Albarracin (2017, DOI: `10.1016/j.jesp.2016.07.009`), Yeung, Yay & Feldman (2022, $g=0.45$ $[0.14, 0.77]$), and JPSP (2026, DOI: `10.1037/pspa0000476`).

The K1 sufficiency model (analytical immediate expectations $E[R_A(0^+)]=1.0771$, $E[R_O(0^+)]=0.3590$ under $\mu=0, \kappa=2.25, \sigma_A=1.2, \sigma_S=0.4$) demonstrates that temporal reversal can arise solely from epistemic uncertainty asymmetry ($\sigma_S < \sigma_A$). However, calibration against retrospective life-course data under a realistic Poisson arrival process reveals an observational identifiability boundary among decision-time weight ($q$), the irreversible action tail ($p_{\text{irrev}}$), and the counterfactual Boltzmann weight ($\beta$). This protocol freezes a 2x2 + zero-agency assigned-control experimental design that separates uncertainty asymmetry from default-action mapping and choice-conditioning bias.

## 2. Causal Label Audit and Test Family (`P1-P4` Primary, `S1-S6` Secondary)

Comparisons conditioned on free choices (`SWITCH`/`STAY`) or realized loss outcomes ($X_c < 0$) carry self-selection and collider bias. Accordingly, the confirmatory family is restricted strictly to 4 randomization-based tests that do not condition on post-randomization choice (`P1-P4`, Holm-Bonferroni $m=4$, $\alpha_{\min}=0.0125$):

| Test (Class) | Randomized Factor | Conditions on Choice | Estimand | Permitted Interpretation |
| :--- | :--- | :---: | :--- | :--- |
| **`P1`** (`T1_choice_EQ`, **Primary**) | Default fund (`STD_EQ`/`REV_EQ`, $\sigma_1=\sigma_2=0.80$) | **No** ($N_{\text{EQ}}=488$) | $P(\text{SWITCH}\mid\text{EQ})-0.50$ | **Causal:** Pure default/inaction choice tendency under equal uncertainty ($t=0$). |
| **`P2`** (`T2_choice_REV_ASYM`, **Primary — Bottleneck**) | `REV_ASYM` cell (Default = 1.20, Alternative = 0.40) | **No** ($n=244$) | $P(\text{SWITCH}\mid\text{REV\_ASYM})-0.50$ | **Causal:** Under opposing predictions ($t=0$), uncertainty avoidance ($>0.50$) vs. omission bias ($<0.50$). |
| **`P3`** (`T3_mapping_x_unc_ITT`, **Primary**) | 2x2 cell (`STD/REV` x `EQ/ASYM`) | **No** ($N=976$) | 2x2 ITT interaction ($\Delta R$) | **Causal (ITT):** Default-variance mapping x uncertainty interaction (*not pure agency*). |
| **`P4`** (`T4_assigned_unc`, **Primary**) | `BONUS_ASSIGNED` ($\sigma=0.40$ vs 1.20) | **No** ($N=976$, 50/50) | $E[\Delta R\mid 0.40]-E[\Delta R\mid 1.20]$ | **Causal:** Pure counterfactual uncertainty effect under zero agency. |
| *`S1-S4`* (**Secondary**) | Conditional subgroup slices | **Yes** (`SW`/`ST` or $X_c<0$) | Conditional differences & TOST | **Non-causal / Underpowered / Collider-biased** (not a primary confirmatory test). |
| *`S5 / H5`* (**Secondary**) | `PRIMARY_FREE` + `BONUS_ASSIGNED` | `H5a`: Yes / `H5b,c`: No | `resp_t0p`, `resp_t1`, $\Delta\text{Resp}$ | `H5a` **non-causal**; `H5b` 2x2 $\Delta\text{Resp}$ TOST ($\pm 0.20$ SD) underpowered (`0.000`); `H5c` TOST $d=0.20$ power `0.852`. |
| *`S6`* (**Secondary — Model Comparison**) | `BONUS_ASSIGNED` ($\sigma=0.40$ vs 1.20) | **No** ($N=976$) | Tobit BIC + 80/20 held-out log-loss (`Boltzmann` vs `top-1` vs `top-2`) + $\hat{\beta}_{\text{lab}}$ | **Within-task secondary model comparison and external constraint:** Because `top-1 = lim_{beta->inf} Boltzmann`, unpenalized held-out log-loss alone cannot separate `top-1` from high-$\beta$ Boltzmann (`50-55%`); BIC and interior-boundary check are read jointly. |

## 3. Sample-Size Power Lock and `S6` Generative Model Recovery

### 3.1. Primary Family Power Lock ($m=4$, Holm $\alpha_{\min}=0.0125$)
Monte Carlo power analysis (`pismanlik_2x2_analiz.py --power-only --mc-reps 4000 --seed 20261224`) yields a sample-size lock of **$n_{\text{cell}}=244$** per cell for bottleneck test `P2` ($N_{\text{analysis}}=976$; $N_{\text{recruit}}=1,220$ allowing 20% exclusion): `P1` ($p=0.41$): `0.922`; `P2` ($p=0.62$): `0.901`; `P3` ($f=0.15$): `0.986`; `P4` ($d=0.25$): `0.919`.

### 3.2. `S6` Tobit Generative Model Recovery (`Boltzmann` vs. `top-1` vs. `top-2`)
When deterministic `top-1` (highest foregone draw) and `top-2` (mean of the two highest foregone draws) are evaluated as point predictions, or when $[0,100]$ VAS boundary censoring is ignored, held-out log-loss diverges to $+\infty$. The analysis script (`pismanlik_2x2_analiz.py`, `--model-recovery --seed 20261224`) evaluates all three candidate models under a **$[0,100]$ censored Gaussian (Tobit) likelihood** with shared observation noise ($\sigma_\varepsilon \ge 1.0$) estimated on the training split (`top-1`/`top-2`: $k=4$; `Boltzmann`: $k=5$).

Results for $N=976$, $N_{\text{cf}}=12$, identical 80/20 train/test splits, `reps=40`:

| Noise SD | True Generative Model | BIC Win % (`B` / `T1` / `T2`) | 80/20 Held-Out Log-Loss Win % (`B` / `T1` / `T2`) | Mean Held-Out Tobit Log-Loss (`B` / `T1` / `T2`) | $\hat{\beta}_{\text{Tobit}}$ Median `[5%, 95%]` |
| :---: | :--- | :---: | :---: | :---: | :---: |
| `12.0` | `Boltzmann(beta=0.30)` | **`100.0` / `0.0` / `0.0`** | **`100.0` / `0.0` / `0.0`** | **`3.0351`** / `3.0696` / `3.0636` | **`0.29`** `[0.24, 0.36]` |
| `12.0` | `Boltzmann(beta=1.00)` | **`100.0` / `0.0` / `0.0`** | **`90.0` / `5.0` / `5.0`** | **`3.3269`** / `3.3546` / `3.3580` | **`1.00`** `[0.84, 1.33]` |
| `12.0` | `Boltzmann(beta=1.50)` | **`100.0` / `0.0` / `0.0`** | **`95.0` / `2.5` / `2.5`** | **`3.3847`** / `3.4124` / `3.4315` | **`1.47`** `[1.22, 2.04]` |
| `12.0` | `top-1` | **`0.0` / `100.0` / `0.0`** | `42.5` / **`55.0`** / `2.5` | `3.5721` / **`3.5709`** / `3.6034` | `6.00` `[5.18, 6.00]` *(boundary)* |
| `12.0` | `top-2` | **`0.0` / `0.0` / `100.0`** | `0.0` / `5.0` / **`95.0`** | `3.5510` / `3.5434` / **`3.5201`** | `5.59` `[0.79, 6.00]` |
| `18.0` | `Boltzmann(beta=0.30)` | **`90.0` / `0.0` / `10.0`** | **`90.0` / `2.5` / `7.5`** | **`3.1914`** / `3.2052` / `3.2033` | **`0.31`** `[0.19, 0.46]` |
| `18.0` | `Boltzmann(beta=1.00)` | **`97.5` / `2.5` / `0.0`** | **`95.0` / `2.5` / `2.5`** | **`3.4962`** / `3.5121` / `3.5134` | **`1.02`** `[0.70, 1.34]` |
| `18.0` | `Boltzmann(beta=1.50)` | **`95.0` / `5.0` / `0.0`** | **`72.5` / `25.0` / `2.5`** | **`3.5902`** / `3.5979` / `3.6085` | **`1.43`** `[1.15, 2.04]` |
| `18.0` | `top-1` | **`0.0` / `100.0` / `0.0`** | `40.0` / **`50.0`** / `10.0` | `3.7940` / **`3.7926`** / `3.8107` | `6.00` `[3.16, 6.00]` *(boundary)* |
| `18.0` | `top-2` | **`0.0` / `0.0` / `100.0`** | `15.0` / `10.0` / **`75.0`** | `3.7535` / `3.7514` / **`3.7402`** | `2.50` `[0.74, 6.00]` |

**Secondary `S6` Pre-Frozen Decision Rule:** For the `Boltzmann` family to be judged superior, three joint criteria are required: (i) lowest full-sample BIC, (ii) lower 80/20 held-out Tobit log-loss than both `top-1` and `top-2`, and (iii) the interior-point estimate bound $\hat{\beta}_{\text{lab}} < 5.0$. Because of the nested limit ($\text{top-1} = \lim_{\beta\to\infty}\text{Boltzmann}$), `S6` is not a direct estimate of life-course $\beta$, but an **external model-comparison constraint** narrowing retrospective model families.

## 4. Short Paper Draft (Pre-Frozen Protocol — No Human Data)

### *Orphan Exploration Bonus, Responsibility Dissociation, and Regret Reversal: A 2x2 Experimental Protocol Separating Uncertainty Asymmetry from Default Mapping*

Whether the action/inaction temporal regret reversal (Gilovich & Medvec, 1994, 1995) is driven by personal agency or by counterfactual uncertainty asymmetry cannot be identified in free-choice designs due to self-selection. This work provides a pre-frozen 2x2 + zero-agency assigned-control (`BONUS_ASSIGNED`) experimental protocol separating uncertainty asymmetry ($\sigma_S=0.40$ vs. $\sigma_A=1.20$) from default-action mapping (`STD` vs. `REV`), together with complete participant materials, a local browser dry-run tool, and an executable analysis/recovery script. The primary confirmatory family consists of 4 causal tests unconditioned on post-randomization choice (`P1-P4`, Holm $m=4$, $n=244$/cell, $N=976$ valid / 1,220 recruited); secondary module `H5` examines responsibility-regret dissociation, while secondary module `S6` compares `Boltzmann` vs. `top-1`/`top-2` counterfactual weighting rules under a `[0,100]` Tobit likelihood. Synthetic validations confirm that Tobit MLE recovers $\hat{\beta}$ without bias and BIC separates the three families at `90-100%`, whereas unpenalized held-out log-loss alone is non-discriminating (`50-55%`) between `top-1` and high-$\beta$ Boltzmann because `top-1` is the $\beta \to \infty$ limit. No human data have been collected; the short laboratory horizon ($N_{\text{cf}}=12$) is not equated with multi-year autobiographical regret reversal, and any human data collection requires prior IRB approval.

## 5. Reproducibility Commands

```bash
python3 zenodo/pismanlik_2x2_analiz.py --power-only --mc-reps 4000 --seed 20261224
python3 zenodo/pismanlik_2x2_analiz.py --model-recovery --seed 20261224
python3 zenodo/pismanlik_2x2_analiz.py --demo --n-per-cell 244 --seed 20261224
python3 zenodo/run_dry_run_check.py
```
