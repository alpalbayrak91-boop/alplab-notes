# risky-choice-compact-formula (v1.0.0)

- **Active Software Repository:** [`alpalbayrak91-boop/risky-choice-compact-formula`](https://github.com/alpalbayrak91-boop/risky-choice-compact-formula)
- **Former/Source Zenodo Record:** `10.5281/zenodo.25130729` (2026-12-12)
- **Original Archive (byte-for-byte):** [`./zenodo/alpalbayrak91-boop/risky-choice-compact-formula-v1.0.0.zip`](zenodo/alpalbayrak91-boop/risky-choice-compact-formula-v1.0.0.zip)
- **License:** Code under MIT (matching the Zenodo release); accompanying documentation and summary tables under CC-BY-4.0 (see root [`LICENSE`](../LICENSE)).

## What is shown
An 8-parameter closed-form formula (`model.py`) and a 12-parameter closed-form extension (`model12.py`) predicting aggregate option-B choice shares across the 9,831 human risky-choice problems of `choices13k` (Peterson et al., *Science* 2021), evaluated across 50 random train/test splits and transferred zero-shot (frozen parameters fit on `choices13k`) to the 180 calibration menus of the historical academic Choice Prediction Competition 2018 benchmark (`CPC18`, Plonsky, Erev & Ert, 2017, Zenodo `10.5281/zenodo.845873`).

## How it was verified
- Reproducible NumPy/SciPy evaluation scripts (`fit_eval.py`, `reproduce_12p.py`, `aggregate_robustness.py`, `check_scale_invariance.py`) with stored 50-split and CPC18 transfer outputs (`results.json`, `results_12p.json`) and GitHub Actions CI (`robustness.yml`).
- Upstream `choices13k` and `CPC18` datasets are fetched at runtime from their public archives rather than redistributed.
- Archive checksum verified 1/1 against live Zenodo MD5 (`91a453fc3ec1e606c03276b565cd3c70`, `518,629` bytes).

## What was not verified
- Models predict aggregate choice shares across problems, not individual-level heterogeneity or sequential feedback learning (`CPC18` feedback blocks beyond one-shot/calibration risk menus).
- On the 15 `CPC18` menus where Option A is a multi-outcome lottery (absent from `choices13k`), evaluation relies on the documented generator-expectation rule; results with and without those 15 menus are reported separately.
- No external journal peer review or typeset LaTeX/PDF manuscript is included in v1.0.0.

## AI contribution
AI models assisted in symbolic/closed-form candidate search, Python fitting and robustness scripts, and documentation under Alp Albayrak's direction.
