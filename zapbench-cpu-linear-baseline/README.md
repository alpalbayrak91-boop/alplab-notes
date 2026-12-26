# ZAPBench CPU-Only Exact-Gram Ridge + L1 Linear Baseline (C256_global_L1_exact)

- **Former Zenodo Record:** `10.5281/zenodo.25628909` (published 2026-12-25, retracted under grace period 2026-12-26)
- **Original Files (byte-for-byte):** [`./zenodo/`](zenodo/)
- **License:** Documentation and JSON outputs under CC-BY-4.0; Python code under MIT (`zenodo/LICENSE` and root [`LICENSE`](../LICENSE)).

## What is shown
On the public whole-brain larval zebrafish ZAPBench dataset (`240930_traces`, `71,721` neurons, `C = 256`, `H = 32`), an `8,224`-parameter per-neuron linear model combining exact streaming Gram-matrix Ridge regression (`alpha = 1000.0`, without per-neuron training-mean centering) and 500 Adam steps of exact L1 fine-tuning runs on 2 CPU cores in `636.5 s` (`10.6 min`) and improves slightly over the official ICLR 2025 JAX `C=256 linear` baseline on `in8` (`0.02536` vs `0.02548`), `all9` (`0.02563` vs `0.02576`), `dark` (`0.02241` vs `0.02266`), and `taxis` (`0.02782` vs `0.02802`).

## How it was verified
- Unit test suite (`zenodo/test_zapbench_c256_l1.py`) checking streaming Gram accumulation and L1 gradient steps.
- Full-brain run receipt stored in `zenodo/zapbench_fullbrain_c256_l1_20261223.json`.
- All 5 payload files verified against `zenodo/SHA256SUMS.txt` (`92768bd3e2e99aabfdc80640582f290ffa33ec2fcf674972e3dc213c35630e5a`).

## What was not verified
- Trails nonlinear/cross-neuron `C=256` baselines (`tsmixer` `0.02419`, `unet` `0.02405`) and `stimulus` on `taxis` (`0.02683`).
- Single larval zebrafish specimen (`240930_traces`) and a single frozen Adam seed (`seed=42`); cross-animal generalization and multi-seed variance were not tested.
- No external peer review or typeset LaTeX/PDF manuscript is included.

## AI contribution
AI coding and research assistants helped implement the streaming NumPy solver, unit tests, literature comparison, and documentation under Alp Albayrak's direction; metrics come from direct Python execution on public ZAPBench data.
