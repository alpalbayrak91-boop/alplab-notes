# AlpLab notes

Smaller works and work in progress.

| Folder | What it is | Status |
|---|---|---|
| [zapbench-cpu-linear-baseline](zapbench-cpu-linear-baseline) | A linear model for the ZAPBench zebrafish brain activity benchmark that runs on 2 CPU cores in about 11 minutes. Slightly better than the official linear baseline (MAE 0.02536 vs 0.02548), behind the nonlinear models. One seed. | Finished |
| [regret-reversal-protocol-tr](regret-reversal-protocol-tr) | Plan, participant materials and analysis code for a regret experiment. In Turkish. | No participant data collected |
| [mod8-even-cycle-runs](mod8-even-cycle-runs) | Two linear lower bounds for runs of consecutive even cycle lengths through an edge of a 3-connected cubic graph fail along explicit infinite sequences. Written proof, graph certificates and Python checks; Lean covers only the arithmetic. | Not peer reviewed |
| [cubic-no-cycles-mod-k-lean](cubic-no-cycles-mod-k-lean) | Lean 4 proof that for every k ≥ 5 there are arbitrarily large 2-connected cubic graphs with no cycle of length divisible by k, with a Python check on 30 graphs. | Not peer reviewed |
| [xladder-cycle-lengths-lean](xladder-cycle-lengths-lean) | Lean 4 (Mathlib) description of all cycle lengths of the X-ladder graphs, with a brute-force Python check. | Not peer reviewed |

The last three folders were first published on Zenodo on 25 and 26 December 2026 (records 25634301, 25632710 and 25650981) and were moved here on 26 December 2026. Their files are unchanged, so `sha256sum -c SHA256SUMS.txt` still works in each folder. All three are under CC BY 4.0.

AI models helped write the code and the text. Each folder says how, and lists its licence.

Alp Albayrak, Istanbul
