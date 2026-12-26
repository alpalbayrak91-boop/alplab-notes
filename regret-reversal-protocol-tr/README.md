# Pre-Frozen 2x2 Regret Reversal Experimental Protocol & Tobit Model Recovery

- **Former Zenodo Record:** `10.5281/zenodo.25622559` (published 2026-12-25 in Turkish, retracted under grace period 2026-12-26)
- **English Translations:** [`regret_reversal_2x2_protocol_en.md`](regret_reversal_2x2_protocol_en.md) · [`participant_materials_en.md`](participant_materials_en.md)
- **Original Turkish Files & Code (byte-for-byte):** [`./zenodo/`](zenodo/)
- **License:** Protocol text and participant materials under CC-BY-4.0; Python and HTML/JS dry-run code under MIT (see root [`LICENSE`](../LICENSE)).

## What is shown
A pre-frozen `2x2` (`STD/REV` default-action mapping x `EQ/ASYM` uncertainty spread `sigma = 0.40` vs `1.20` USD) plus zero-agency assigned-control (`BONUS_ASSIGNED`) experimental protocol designed to separate counterfactual uncertainty asymmetry from default mapping and free-choice self-selection bias. Includes full 10-screen participant materials, a local browser dry-run application (`zenodo/deney_dry_run.html`), a 14-bot synthetic harness (`zenodo/run_dry_run_check.py`), and an analysis/power/Tobit recovery script (`zenodo/pismanlik_2x2_analiz.py`). Under `[0, 100]` censored Gaussian (Tobit) likelihood (`N = 976`, `N_cf = 12`, 40 reps), BIC recovers `Boltzmann`, `top-1`, and `top-2` 90.0-100.0% of the time at noise SD 12.0 and 18.0, whereas unpenalized 80/20 held-out log-loss alone cannot separate `top-1` from high-`beta` Boltzmann (50.0-55.0%) because `top-1 = lim_{beta->inf} Boltzmann`.

## How it was verified
- Synthetic Monte Carlo power analysis (`--power-only --mc-reps 4000 --seed 20261224`): primary family (`P1..P4`, Holm `m = 4`, `n = 244/cell`, `N = 976`) achieves power `0.922`, `0.901`, `0.986`, and `0.919`.
- Synthetic Tobit model recovery (`--model-recovery --seed 20261224`) and 14-bot end-to-end dry-run check (`run_dry_run_check.py`).
- All 6 original payload files verified against `zenodo/SHA256SUMS.txt` (`893d5f2481bf1b519d1d3bbe67d1465caed0f7b0750d7291c65fb0087a787b09`).

## What was not verified
- **Zero human participant data:** No human subjects have been recruited or tested; ethics board (IRB) approval is required prior to any human data collection.
- Short laboratory exposure (`N_cf = 12`) does not test multi-year autobiographical regret reversal.
- Minor docstring version tag mismatch inside original archive (`run_dry_run_check.py` mentions schema `v1.3` while `zenodo_metadata.json` states `v1.4`).

## AI contribution
Large language models assisted with analytical derivations, Python/HTML simulation tools, the original Turkish protocol text, and the English translations. Scope, verification rules, and editorial responsibility rest with Alp Albayrak.
