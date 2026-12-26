# Sublinear Refutation of Linear Lower Bounds for Consecutive Even Cycle Runs in 3-Connected Cubic Graphs

**Author:** Alp Albayrak (Independent Researcher, Istanbul, Türkiye)  
**Date:** 25 December 2026  
**Version:** 1.0.1  
**Language:** English (`eng`)  
**Status:** Working draft / pre-review research bundle (not yet peer-reviewed by an independent journal referee)  
**License:** CC-BY-4.0

## Overview

For an edge `e` of a simple 3-connected cubic graph `G`, let `C(e)` denote the set of lengths of simple cycles containing `e`, and let `RE(e)` denote the maximum length of a run of consecutive even cycle lengths `L, L+2, ..., L+2(k-1)` in `C(e)`. Define `r(n) = min RE(e)` over all 3-connected cubic graphs on `n` vertices and all edges `e`, and `r_b(n)` analogously over bipartite 3-connected cubic graphs.

This bundle presents:
1. **Sublinear refutation of the linear lower bounds** `r(n) >= floor(n/6) + 1` and `r_b(n) >= floor(n/4) + 1` along explicit infinite vertex-count sequences `n_k` via iterated 3-sum constructions seeded by the Petersen graph (`n_k = 10 * 9^(k-1)`, `k >= 10`) and the 50-vertex bipartite non-Hamiltonian Georges–Kelmans graph `GK50` (`n_k = 50 * 49^(k-1)`, `k >= 17`), together with a self-contained classical proof (Lemmas R-A, R-B, R-C).
2. **Complementary upper bounds and small lower bound:** `r(n) <= floor(n/6) + 1` (T1), `r_b(n) <= floor(n/4) + 1` (T2), and `RE(e) >= 1` (T3, proved via Menger's theorem + odd cycle + cubic parity, together with the 5-vertex Bowtie counterexample showing why a cycle-space coset proof fails).
3. **Exhaustive small-n census (`n = 4, 6, ..., 22`)** over all 5,909,292 3-connected cubic graphs (3,599 bipartite) at `n = 22` and explicit structural certificates for both seeds and their `G2` 3-sum graphs (`n = 90` and `n = 2450`).
4. **Explicitly open questions preserved:** Whether `r(n) -> infinity`, `r_b(n) -> infinity`, `RE(e) >= 2` (`G != K_4`), and the existence of cycles of length `0 mod 8` in all 3-connected cubic graphs (Lyngsie–Merker) remain open.

## Contents

1. `mod8_even_cycle_runs_refutation.md` — Complete self-contained English manuscript (definitions, `n = 4..22` census, T1/T2/T3, full classical proof of Lemmas R-A/R-B/R-C, R1/R2 certificates, open questions, and references).
2. `verify_r1_r2_seeds.py` — Standalone Python 3 (+ C++17 unit-propagation Hamiltonian solver) verifier checking the Petersen graph (`IheA@GUAo`, exact `{3,4,6,7}` port-to-port path lengths across all 10 deletions and 30 port pairs) and the 50-vertex Georges–Kelmans graph `GK50` (simple, cubic, bipartite `25+25`, girth 6, `0/1225` separating pairs, `50/50` same-color ports, exact `NON_HAMILTONIAN` proof).
3. `generate_g2_certificates.py` — Deterministic 3-sum generator and structural verifier producing `r1_g2_n90_certificate.json` (`n = 90, m = 135`, exact `0/4005` separating pairs) and `r2_g2_n2450_certificate.json` (`n = 2450, m = 3675`, `1225+1225` bipartition, `0` monochrome edges, `50/50` exact 3-edge-cut blocks).
4. `r1_g2_n90_certificate.json` — Edge list, SHA-256 digest, and structural certificate for R1 `G2` (`n = 90`).
5. `r2_g2_n2450_certificate.json` — Edge list, bipartition color vector, SHA-256 digests, and structural certificate for R2 `G2` (`n = 2450`).
6. `Mod8Refutation.lean` — Pure-Init Lean 4 module (0 Mathlib, 0 `sorry`, 12 theorems) verifying the **arithmetic thresholds** (`k >= 10` for Petersen, `k >= 17` for `GK50`), Lemma 1.6 of T1, and the T3 cubic parity + Bowtie counterexample.
7. `zenodo_metadata.json` — Zenodo deposit metadata.
8. `SHA256SUMS.txt` — Cryptographic checksums of all package files.

## Explicit Verification Scope

- **Classical proof (manuscript §4):** Lemmas R-A (3-connectivity and bipartiteness preservation under 3-sum), R-B (3-edge cut parity and single port-to-port path reduction), and R-C (`n_k`, `c(G_k)` recurrences and `RE(e) <= floor(c(G_k)/2) - 1`) are proved classically in full.
- **Computational seed & `G2` certificates (`verify_r1_r2_seeds.py`, `generate_g2_certificates.py`):** Independently verified by Python 3 and an exact C++17 backtracking solver.
- **Lean 4 scope (`Mod8Refutation.lean`):** Strictly verifies the arithmetic threshold inequalities (`cPetersen k / 2 - 1 < nPetersen k / 6 + 1` for `k >= 10` and `cGeorges k / 2 - 1 < nGeorges k / 4 + 1` for `k >= 17`), T1 Lemma 1.6, and T3 parity/Bowtie. The 3-sum graph construction, circumference recurrence, and seed graphs are **not** formalized in Lean 4.

## Reproduction Commands

```bash
sha256sum -c SHA256SUMS.txt
python3 verify_r1_r2_seeds.py
python3 generate_g2_certificates.py
lean Mod8Refutation.lean
```

## AI Disclosure and Terms

AI language models assisted in literature lookup, certificate search, drafting the manuscript, and writing the Python verification scripts and Lean 4 arithmetic proofs. All computational certificates and arithmetic theorems were verified mechanically via Python 3, C++17, and Lean 4, and the author takes full responsibility for the deposit. This open-science deposit is intended strictly for peaceful, non-military mathematical research under CC-BY-4.0.
