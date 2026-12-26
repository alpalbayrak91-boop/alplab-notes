# ZAPBench CPU-Only Exact-Gram Ridge + L1 Linear Baseline (`C256_global_L1_exact`)

- **Author:** Alp Albayrak (İstanbul, Türkiye) · AlpLab
- **Date:** 2026-12-23 (public package hygiene update: 2026-12-25)
- **Package ID:** `ZAPBENCH-CPU-L1-C256-20261223`
- **Target Dataset:** ZAPBench `240930_traces` (`7,879 x 71,721` float32 whole-brain larval zebrafish neural activity traces, public GCS `zapbench-release`, `C = 256`, `H = 32`).
- **Compute Cost:** `636.5 s` (`10.6 min`) on 2-core CPU (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`), **0 GPU**, **0 USD**, pure Python + NumPy + requests.
- **License:** MIT License (code: `*.py`), CC-BY-4.0 (documentation and numerical summary artifacts: `README.md`, `*.json`). See `LICENSE`.

## Key Result

Removing static per-neuron training-mean centering (`global`) and applying 500 Adam steps of exact L1 (MAE-aligned) fine-tuning from an exact full-brain streaming Ridge warm-start (`alpha = 1000.0`, `8,224` parameters across `197,663,076` training neuron-windows) **outperforms the official ICLR 2025 JAX `C=256 linear` baseline on all four summary metrics** (`in8`, `all9`, `dark`, and unseen holdout `taxis`) on all `71,721` neurons, while running end-to-end on a 2-core CPU in ~10.6 minutes.

| Model (`N = 71,721`, `H = 32`) | Context | Source / Hardware | `in8` MAE | `all9` MAE | `dark` MAE | `taxis` MAE (OOD) |
|---|---:|---|---:|---:|---:|---:|
| **`C256_global_L1_exact` (This package)** | **256** | **2-core CPU (`636.5 s`, 0 USD)** | **0.02536** | **0.02563** | **0.02241** | **0.02782** |
| Official `linear` (`combined.json`) | 256 | ICLR 2025 (JAX GPU/TPU) | 0.02548 | 0.02576 | 0.02266 | 0.02802 |
| `C256_per_neuron_train_mean` L2 Ridge (ablation) | 256 | 2-core CPU (`1,069.2 s`) | 0.02568 | 0.02595 | 0.02350 | 0.02812 |
| `C4_per_neuron_train_mean` L2 Ridge (ablation) | 4 | 2-core CPU (`420.5 s`) | 0.02908 | 0.02911 | 0.02569 | 0.02939 |
| Official `mean` (`combined.json`) | 256 | ICLR 2025 | 0.02840 | 0.02857 | 0.02261 | 0.02992 |
| Official `stimulus` (`combined.json`) | 256 | ICLR 2025 | 0.03021 | 0.02984 | 0.02682 | 0.02683 |
| Official `tsmixer` (`combined.json`, nonlinear ref.) | 256 | ICLR 2025 (JAX GPU/TPU) | 0.02419 | 0.02453 | 0.02147 | 0.02725 |
| Official `unet` (`combined.json`, nonlinear ref.) | 256 | ICLR 2025 (JAX GPU/TPU) | 0.02405 | 0.02442 | 0.02165 | 0.02735 |

Delta vs official ICLR 2025 `C=256 linear`:
- `in8` MAE: **`-0.00012`** (`0.02536` vs `0.02548`)
- `all9` MAE: **`-0.00013`** (`0.02563` vs `0.02576`)
- `dark` MAE: **`-0.00025`** (`0.02241` vs `0.02266`; also below `mean_c256 = 0.02261`)
- `taxis` MAE: **`-0.00020`** (`0.02782` vs `0.02802`)

## Single-Command Reproduction

Requirements: Python 3.10+, `numpy`, `requests`, ~2.5 GB temporary disk space in `/tmp` (automatically deleted after evaluation unless `--keep-memmap` is passed).

```bash
pip install numpy requests
python3 -m unittest test_zapbench_c256_l1.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 run_zapbench_c256_l1.py
```

Raw verified output from the `2026-12-23` full-brain run is included in `zapbench_fullbrain_c256_l1_20261223.json`.

## Post-ICLR 2025 Novelty Check

- **ZAPBench (ICLR 2025, `arXiv:2503.02618` / `arXiv:2503.00073`):** Establishes the `C=4` and `C=256` JAX/GPU/TPU baselines (`linear`, `mean`, `stimulus`, `tide`, `time-mix`, `tsmixer`, `unet`). The official repository (`github.com/google-research/zapbench`, Apache 2.0) has no PR-based leaderboard submission workflow; independent open archival (Zenodo + GitHub) is the standard publication route.
- **SimpleTES (`arXiv:2604.19341v2`, Jul 2026):** Residual per-neuron network blended with a linear-trend baseline and closed-form per-horizon least-squares weights; on the ZAPBench `C=4, H=32` setting it reports a horizon-averaged test MAE of `0.0259` (improving over ERA at `0.0283` and the `C=4` volumetric U-Net at `0.0292`).
- **Nethobench (`bioRxiv 2026.10.07.757249v2`, Nov 2026):** Cites ZAPBench and uses per-channel Ridge and GRU baselines on another neural dataset.
- **Positioning:** As of `2026-12-25`, no prior standalone, zero-GPU, pure-NumPy streaming exact-Gram Ridge warm-start + exact L1 linear baseline for ZAPBench (`71,721` neurons in `~10.6 min` on 2 CPU cores) was found that beats the official ICLR 2025 `C=256 linear` baseline on all four summary metrics.

## Explicit Limitations

1. **Nonlinear / cross-neuron gap remains:** As an `8,224`-parameter per-neuron linear model with no cross-neuron spatial mixing or stimulus input, `C256_global_L1_exact` still trails nonlinear/mixing `C=256` baselines (`tsmixer`, `time-mix`, `unet`: `in8 ~0.0241`, `taxis ~0.0273`) and `stimulus` on `taxis` (`0.02683`).
2. **Single-specimen benchmark:** ZAPBench `240930_traces` is a single larval zebrafish recording; cross-animal generalization is not tested here.
3. **Single frozen seed:** The 500-step L1 Adam fine-tuning uses a single frozen seed (`seed=42`) carried over directly from the `2,048`-neuron validation study without full-brain multi-seed variance sweeps.
4. **Streaming bandwidth:** Full reproduction downloads `2.37 GB` of public zarr3 chunks from GCS.

## AI Usage Disclosure

This codebase, experimental protocol, unit tests, and documentation were developed in AlpLab (İstanbul, Türkiye) by Alp Albayrak in collaboration with AI research assistants (used for code implementation, streaming math verification, literature checks, and drafting), with all numerical results independently computed via live Python execution on public ZAPBench data and verified by unit tests.
