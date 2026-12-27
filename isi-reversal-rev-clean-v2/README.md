# Artifact-Guarded Steady-State ISI Reversal (`REV_CLEAN_V2`) in High-Current Somatic Patch-Clamp Recordings: Protocol-Ceiling Audit and Multi-Cohort Reanalysis

- **Author:** Alp Albayrak
- **Version:** `1.0.0` (`2026-12-26`)
- **Artifact Type:** Open Technical Note, Pre-Frozen Criteria & Statistical Verification Archive (staged for `alplab-notes`)
- **Licenses:** Text, tables, and JSON summaries under **CC-BY-4.0**; Python verification code under **MIT** (see `LICENSE` and `CITATION.cff`).

## Abstract

High-current somatic patch-clamp recordings approaching depolarization block exhibit classical firing-rate rollover and steady-state interspike-interval (ISI) elongation driven by cumulative voltage-gated sodium-channel inactivation and related conductances (Bianchi et al., 2012; Tucker et al., 2012; Dovzhenok & Kuznetsov, 2012). This technical note does **not** claim first discovery of that biophysical phenomenon. Instead, it contributes: (1) a locally pre-frozen, artifact-guarded objective decision rule (`REV_CLEAN_V2`) separating genuine steady-state somatic slowing across current steps from early spike cessation, resting-potential drift, action-potential amplitude collapse, trough depolarization, and within-sweep late adaptation; (2) a dynamic-range ceiling audit of standard Allen Cell Types `1.0 s` Long Square recordings (`0/95` clean reversals because `45/48 = 93.8%` of eligible audit cells attain minimum steady-state ISI at their highest sustained step); and (3) a multi-cohort reanalysis across room-temperature (`~25 °C`, `DANDI:000008/0.211014.0809`) and physiological-temperature (`33–34 °C`, `DANDI:000035/0.211014.0808`) mouse motor-cortex Patch-seq recordings together with a closed four-dataset `Lamp5` external-validation gate (`DANDI:000020`, `DANDI:000630`, `DANDI:000636`, `DANDI:000035`).

In high-current `0.60 s` steps at `~25 °C` (`DANDI:000008`), `REV_CLEAN_V2` holds in `16/129` (`12.40%`, Wilson 95% CI `[7.78%, 19.20%]`, one-sided exact binomial `p = 8.23e-9` against `p_0 = 0.02`) in an independent holdout cohort and `30/257` (`11.67%`) across unique mice, with two-stage replication of `Burstiness` (`p_holm = 0.0410`). At `33–34 °C` (`DANDI:000035`, `172` eligible cells clustered in `8` mice), evidence is weaker and sensitivity-fragile: `H1_pt` (`8/172 = 4.65%`, Wilson 95% CI `[2.38%, 8.91%]`, `p_raw = 0.0232`, `p_holm2 = 0.0232`) loses statistical significance when `low quality` RNA cells are excluded (`6/164 = 3.66%`, `p = 0.1127`) and its 8-mouse cluster-bootstrap 95% CI (`[1.87%, 7.14%]`) crosses `2%`; `H2_pt` (`Burstiness`, `n = 7` vs `164` because positive cell `20200406_sample_4` in `mouse_WPOGH` has `Burstiness = NaN`; cell-level `p_raw = 0.00806`, `p_holm2 = 0.0161`) remains positive under within-mouse stratified permutation (`p = 0.0242` / `0.0461`) but drops above `0.05` when `mouse_ZUDOB` is omitted (`p = 0.0727`) and at the paired 5-mouse level (`3/5` positive mice; exact one-sided sign test `p = 0.5000`; exact one-sided Wilcoxon signed-rank `W+ = 12`, `p = 5/32 = 0.15625`). Cross-cohort rate differences (`4.65%` vs `11.67%`, Fisher `OR = 0.369`, `p = 0.0144`; subclass-matched `6/162 = 3.70%` vs `17/181 = 9.39%`, `OR = 0.371`, `p = 0.0499`) do **not** constitute $Q_{10}$ channel-kinetics proof. All analysis rules were locally pre-frozen by cryptographic SHA-256 hash prior to holdout evaluation without external timestamped registry deposit on OSF or AsPredicted.

## 1. Multi-Cohort Summary Matrix

| Cohort & Dataset Version | Temp / Step | Sample & Donor Structure | `DB_COLLAPSE` | `REV_SS_10` | `REV_CLEAN` / `REV_CLEAN_V2` | `Burstiness` & Covariate Tests | Calibrated Status |
| :--- | :--- | :--- | :---: | :---: | :---: | :--- | :--- |
| **Allen Cell Types** (mouse + human) | ~25–34 °C / `1.0 s` Long Square | `95` eligible cells (`47` discovery / `48` audit; `84` donors) | Protocol ceiling `93.8%` (`45/48` audit) | `3/95 (3.2%)` *(all 3 confounded)* | **`0/95 (0.0%)`** *(audit Wilson upper `7.4%`)* | Sublinear $f$–$I$ `79.2%`; within-sweep adaptation `85.4%` | **Rollover regime untested due to current-step ceiling** |
| **`DANDI:000008/0.211014.0809`** (Scala et al., 2021; v2 holdout) | `~25 °C` / `0.60 s` | `129` eligible mice (`135` enrolled; `101` v1 method-dev excluded, `0` overlap) | **`122/129 (94.57%)`** | **`57/129 (44.19%)`** | **`16/129 (12.40%)`**, CI `[7.78%, 19.20%]`, `p = 8.23e-9` | `9/16` cells show `>= 2` clean reversal steps (`ANUPT` 10, `DFYAE` 16) | **Confirmed in independent v2 holdout (`H4_v2`)** |
| **`DANDI:000008/0.211014.0809`** (transcriptomic blind split) | `~25 °C` / `0.60 s` | `257` unique eligible mice (`97` discovery -> `160` blind replication, `0` overlap) | — | — | **`30/257 (11.67%)`** (`13/97` disc., `17/160` repl.) | **`T3 Burstiness` replicated** (`0.3147` vs `0.0000`, `p_holm = 0.0410`); `Kcnd1`, `AP width`, `ISI_min` null; exploratory `Lamp5 8/21 (38.10%)`, `Pvalb 2/67 (2.99%)` *(note `k = 2 < 5`)* | **`Burstiness` replicated; `Lamp5` exploratory only** |
| **`DANDI:000035/0.211014.0808`** (Scala et al., 2021; phys. temp.) | `33–34 °C` / `0.60 s` | `172` eligible cells across **`8` mice** (`0` mouse overlap with `000008`; `0` `Lamp5`) | **`146/172 (84.88%)`** | **`62/172 (36.05%)`** | **`8/172 (4.65%)`**, Wilson `[2.38%, 8.91%]`, `p = 0.0232` *(cluster-boot `[1.87%, 7.14%]`; HQ `6/164, p = 0.1127`)* | **`H2_pt Burstiness`:** `n = 7` vs `164`, `p_holm2 = 0.0161`, stratified perm `p = 0.0242/0.0461`, **LOMO `ZUDOB` `p = 0.0727`**, paired `3/5` (sign `p = 0.5000`, Wilcoxon `p = 0.15625`). **`H3_pt Ra`:** `21.00` vs `18.27 MOhm` (`p = 0.1562`) | **`H1_pt` borderline/fragile; `H2_pt` supportive/partially fragile** |

## 2. Objective `REV_CLEAN_V2` Specification and Calibration Parity

All `DANDI:000008` (v2 holdout + transcriptomic split) and `DANDI:000035` evaluations use a single pre-frozen rule set:
1. **Sweep and cell eligibility:** Positive square current steps of duration `0.55–0.65 s`, pre-stimulus membrane potential `-95.0 <= pre_vm <= -40.0 mV`, sustained firing (`n_spikes >= 5`, `t_last_rel >= 0.30 s`, at least `2` ISIs inside steady-state window `[0.15, 0.60] s`), and at least `4` sustained current levels spanning `>= 60 pA` per cell.
2. **Symmetric full-duration regular sweep set (`full_reg`):** Both baseline `I_min_v2 = argmin(isi_ss_ms)` (ties broken by lowest current; requires `>= 2` sweeps in `full_reg`) and candidate `I_rev` must satisfy `t_last_rel >= 0.51 s` (`85%` of `0.60 s`), `n_spikes >= 8`, and `0.5 <= (isi_ss_ms / isi_all_ms) <= 2.0`.
3. **Artifact guards and reversal inequality:** `I_rev - I_min_v2 >= 20 pA`, `isi_ss_ms(I_rev) >= 1.10 * isi_ss_ms(I_min_v2)`, `|ap_peak_med(min) - ap_peak_med(rev)| < 10.0 mV`, `within_sweep_ap_drop(rev) < 15.0 mV`, `|trough_med(rev) - trough_med(min)| < 5.0 mV`, `|pre_vm(rev) - pre_vm(min)| <= 5.0 mV`, `n_spikes(rev) <= n_spikes(min)`, and `isi_all_ms(rev) >= isi_all_ms(min)`.
4. **Cross-script calibration benchmark (`DANDI:000008` `sub-mouse-ANUPT`, `sample-4`):** `I_min = 1020.0 pA`, `ISI_min = 52.44 ms`, `n_clean_steps = 10`, first clean `I_rev = 1060.0 pA`, `ratio = 1.1045`, `ap_drop = +1.16 mV`.

## 3. Closed `Lamp5` External Validation Gate (Blind 3-NWB Protocol Audits)

The pre-frozen reopening threshold requires **`I_max >= 800–1000 pA` + `6–8` suprathreshold steps + `DB_COLLAPSE`**. All four candidate public Patch-seq datasets failed this gate and remain closed:

| Dataset & Version | Species / Area | Protocol Audit Finding | Gate Status |
| :--- | :--- | :--- | :--- |
| **`DANDI:000020/0.210913.1639`** (Gouwens et al., 2020) | Mouse VISp GABAergic | Low-current Allen Long Square protocol ceiling (`rheobase + 160 pA`) | **CLOSED** |
| **`DANDI:000630/0.230915.2257`** (Chartrand et al., 2023) | Human L1 Patch-seq | Blind 3-NWB check: `I_max = 84–118 pA`, `0/3 DB_COLLAPSE` | **CLOSED** |
| **`DANDI:000636/0.241120.0510`** (Lee et al., 2023) | Human neocortical GABAergic | Blind 3 distinct `LAMP5` donors (`H17.06.013/643599465` `110 pA`, `H17.06.015/652068601` `110 pA`, `H17.26.005/653043901` `120 pA`; stimulus `C1LSFINEST150112`, only `3` suprathreshold `1.0 s` steps, monotone spike counts, `0/3 DB_COLLAPSE`) | **CLOSED (`0/3`)** |
| **`DANDI:000035/0.211014.0808`** (Scala et al., 2021) | Mouse M1 (`33–34 °C`) | `m1_patchseq_phys_temp_meta_data.csv` contains **`0` `Lamp5` cells** (`Sst=110, IT=43, ET=12, Pvalb=10, NP=2, low quality=8`) | **CLOSED (`0` cells)** |

## 4. Methodological Boundaries and Reproducibility Audit (Present vs. Absent Upstream Files)

To enable transparent external inspection without fabricating missing pipeline scripts, the exact reproducibility boundary of this archive is documented below:

1. **Fully verifiable from included JSON artifacts and `verify_stats_and_package.py`:**
   - All proportions, exact binomial tests (`p_0 = 0.02`), Wilson 95% score intervals, power calculations (`n = 120, k_crit = 6`), Holm-Bonferroni step-down adjustments (`m = 2` and `m = 3`), cross-cohort 2x2 Fisher exact tests (`8/172` vs `30/257` and subclass-matched `6/162` vs `17/181`), and exact 5-mouse paired sign (`16/32 = 0.5000`) and Wilcoxon signed-rank (`W+ = 12`, unique rank configuration `{-1, -2, +3, +4, +5}`, `p = 5/32 = 0.15625`, round-half-to-even `0.1562`) tests.
   - Pre-frozen plan hashes embedded at evaluation time:
     - Allen plan hash: `d89449dfb1c0a54dc5af5fb1ba19fbf92218e1c49f7da2f31dd039e145462cfc`; frozen hypotheses hash: `ef12bc04936b99d4a9de71b23fab6d22d01798e00ddec6d428dfc015489ced27`.
     - `DANDI:000008` v2 plan hash: `cbfa951e0b99cc4157e45fd8fff5305f2d7e87879474a378b76433a8bef07e80`; manifest hash: `548c2af9f8bb031baf6ce20b363c89e77edb5cd04cba2b4603b2114691815e6f`.
     - `DANDI:000008` transcriptomic split manifest prefix: `1728fbde5fb0e98f...`; 5-hypothesis hash: `3f04bacdd4228f7b8d8f8bf6e72d61cc4311ceaa02effbfd33f2d06e239d8926`.
     - `DANDI:000035` plan hash: `7498c4d8beea7667a24012afb25794e9483b4a49775a8c244cffd3db34571d89`; manifest hash: `82e939aac8c1e7c1091b913084ced3c7b9cbc619efe7f513e7d54677729ebbb8`.
     - `DANDI:000636` 3-NWB SHA-256 prefixes (first 16 hex chars): `847a188db452ac30` (`643599465`), `23d65d921ad68d3a` (`652068601`), `5bebf6d10158478d` (`653043901`).
2. **Absent upstream extraction scripts and intermediate files (not re-fabricated):**
   - Raw NWB recordings are hosted on the public DANDI Archive and Allen Brain Map (not redistributed here).
   - While Allen Cell Types extraction/audit scripts (`extract_nwb_sweeps.py`, `analyze_isi_reversal.py`, `confirmatory_audit_tests.py`, `test_pipeline.py` [4 unit tests], `discovery_manifest.csv`, `audit_manifest.csv`) exist in the internal `noro/allen_isi_reversal_20261222/` directory, their intermediate JSON inputs (`cohort_split.json`, `*_sweeps.json`, `*_analysis.json`) were ephemeral.
   - For `DANDI:000008` (v2 and transcriptomic split), `DANDI:000035`, and `DANDI:000636`, the ephemeral NWB sweep-extraction Python scripts, manifest CSV/JSON files (`548c2af9...`, `1728fbde...`, `82e939aa...`), and cell-level feature table (`merged_000035.csv`) were executed in transient sandbox storage and not persisted in the workspace; accordingly, cell-level Mann-Whitney/bootstrap/permutation figures (`p_raw = 0.0080643`, LOMO `p = 0.07268`, cluster-bootstrap `[1.87%, 7.14%]`) are preserved as frozen summary outputs in `dandi000035_pt_summary.json` rather than re-synthesized from fabricated scripts.
3. **Biophysical and causal caveats:**
   - Somatic whole-cell recordings do not directly measure axon-initial-segment (AIS) geometry or isolate axonal $\text{Na}^+/\text{K}^+$ channel conductances.
   - Cross-cohort prevalence differences between `DANDI:000035` (`33–34 °C`) and `DANDI:000008` (`~25 °C`) are observational across distinct experiments and mice (`8` vs `257` mice) and are **not** estimates of channel $Q_{10}$.

## 5. Primary Data Sources and References

- **Scala et al. (2021).** Phenotypic variation of transcriptomic cell types in mouse motor cortex. *Nature*, 598(7879), 144–150. `https://doi.org/10.1038/s41586-020-2907-3`
  - Room-temperature dataset: **DANDI:000008/0.211014.0809** (`https://doi.org/10.48324/dandi.000008/0.211014.0809`)
  - Physiological-temperature dataset: **DANDI:000035/0.211014.0808** (`https://doi.org/10.48324/dandi.000035/0.211014.0808`)
  - Metadata repository: `https://github.com/berenslab/mini-atlas`
- **Gouwens et al. (2019).** Classification of electrophysiological and morphological neuron types in the mouse visual cortex. *Nature Neuroscience*, 22(7), 1182–1195. `https://doi.org/10.1038/s41593-019-0417-0`
- **Gouwens et al. (2020).** Integrated morphoelectric and transcriptomic classification of cortical GABAergic cells. *Cell*, 183(4), 935–953.e19. `https://doi.org/10.1016/j.cell.2020.09.057` (`https://doi.org/10.48324/dandi.000020/0.210913.1639`)
- **Chartrand et al. (2023).** Morphoelectric and transcriptomic divergence of the layer 1 interneuron repertoire in human versus mouse neocortex. *Science*, 382(6667), eadf0805. `https://doi.org/10.1126/science.adf0805` (`https://doi.org/10.48324/dandi.000630/0.230915.2257`)
- **Lee et al. (2023).** Signature morphoelectric properties of diverse GABAergic interneurons in the human neocortex. *Science*, 382(6667), eadf6484. `https://doi.org/10.1126/science.adf6484` (`https://doi.org/10.48324/dandi.000636/0.241120.0510`; metadata `https://github.com/AllenInstitute/human_patchseq_gaba`)
- **Bianchi et al. (2012).** On the mechanisms underlying the depolarization block in the spiking dynamics of CA1 pyramidal neurons. *Journal of Computational Neuroscience*, 33(2), 207–225. `https://doi.org/10.1007/s10827-012-0383-y`
- **Tucker et al. (2012).** Pacemaker rate and depolarization block in nigral dopamine neurons: a somatic sodium channel balancing act. *Journal of Neuroscience*, 32(42), 14519–14531. `https://doi.org/10.1523/JNEUROSCI.1251-12.2012`
- **Dovzhenok & Kuznetsov (2012).** Exploring neuronal bistability at the depolarization block. *PLoS ONE*, 7(8), e42811. `https://doi.org/10.1371/journal.pone.0042811`
- **Kim & Connors (2012).** High temperatures alter physiological properties of pyramidal cells and inhibitory interneurons in hippocampus. *Frontiers in Cellular Neuroscience*, 6, 27. `https://doi.org/10.3389/fncel.2012.00027`

## 6. Verification & AI Usage Disclosure

Run the standalone dual-engine verifier (zero `assert` statements; compatible with `python3 -B` and `python3 -B -O`):

```bash
python3 -B verify_stats_and_package.py
python3 -B -O verify_stats_and_package.py
```

**AI Usage Disclosure:** AI coding and research assistants were used for NWB sweep-extraction scripting, statistical verification, literature cross-checking, and editorial drafting. All dataset DOIs, protocol parameters, statistical calculations, fragility bounds, and reproducibility disclosures were verified directly against primary public archives and deterministic verification scripts; no unverified AI-generated claims were retained.
