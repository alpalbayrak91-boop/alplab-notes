# Parity-Preserving C-Reducibility for Planar Vizing's Conjecture (Delta = 6)

- **Former/Source Zenodo Record:** `10.5281/zenodo.25625141` (v1.0.0, 2026-12-25)
- **Original Files (byte-for-byte):** [`./zenodo/`](zenodo/)
- **Companion Follow-Up Archive (Opposite 5-6-5 C-Irreducibility, C96*/C110*, Pure-Init Lean 4):** [`../planar-vizing6-opp565-obstruction/`](../planar-vizing6-opp565-obstruction/)
- **License:** Prose and metadata under CC-BY-4.0; C++17, Python, and shell scripts under MIT (see root [`LICENSE`](../LICENSE)).

## What is shown
Self-contained C++17 certificate exporters and independent zero-shared-code Python/C++ verifiers for parity-preserving C-reducibility exclusions on minimum counterexamples to Vizing's Planar Graph Conjecture at maximum degree `Delta = 6` (class-1 6-edge-coloring of simple planar graphs with `Delta <= 6`). Certifies: (1) 24 interior-parity-preserving `(5,5)`-triangle configurations (`export_ipr_24.cpp` / `verify_ipr_24.py`), (2) 2,520 boundary states for consecutive `5-5-5` triangle fans (`export_thm4_555.cpp` / `verify_thm4_555.py`), and (3) 1,719 boundary states for degree-2 triangle clusters (`export_thm5_d2.cpp` / `verify_thm5_d2.py` / `verify_thm5_independent.cpp`), plus pinched non-planarity diagnostics (`check_v11_pinched.cpp`).

## How it was verified
- End-to-end driver `zenodo/run_all.sh` compiles the C++17 exporters and checks every exported certificate with separate zero-shared-code Python 3 and C++17 verifiers (`independent_verify.py`, `full_audit_and_witness.py`, `verify_thm5_independent.cpp`).
- File checksums verified 16/16 against Zenodo MD5s and `zenodo/SHA256SUMS.txt`.

## What was not verified
- **Does not solve Planar Vizing's Conjecture (`Delta = 6`):** These are local reducibility exclusions only; no global discharging proof is achieved; in the companion archive [`../planar-vizing6-opp565-obstruction/`](../planar-vizing6-opp565-obstruction/), the opposite `5-6-5` cluster is subsequently proved 1-step C-irreducible across all simple disk-planar reducers with `|V'| < 11` (`475,217` cap-maximal graphs across all 65 boundary partitions).
- No Lean 4 / Coq formalization of the planar embedding or Kempe-chain parity arguments is included.
- No external journal peer review or typeset LaTeX/PDF manuscript is included.

## AI contribution
AI reasoning and coding models assisted in formulating the parity-preserving C-reducibility framework, writing the C++17 generators and independent Python/C++ verifiers, and drafting the documentation under Alp Albayrak's direction.
