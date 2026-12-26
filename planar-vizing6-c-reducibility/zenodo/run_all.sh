#!/usr/bin/env bash
set -euo pipefail

echo "=== [1/5] Theorem 1 (T_tri555_r1 -> T_555_wheel, 15,251/15,251) ==="
g++ -O3 -std=c++17 -o verify_discoveries verify_discoveries.cpp
./verify_discoveries
python3 independent_verify.py
python3 full_audit_and_witness.py

echo "=== [2/5] Theorem 3 (Full IPR: 24/24 boundary patterns, 167,621/167,621) ==="
g++ -O3 -std=c++17 -o export_ipr_24 export_ipr_24.cpp
./export_ipr_24
python3 verify_ipr_24.py

echo "=== [3/5] Theorem 4 (No 6-vertex with >=3 five-neighbors, 66,559/66,559) ==="
g++ -O3 -std=c++17 -o export_thm4_555 export_thm4_555.cpp
./export_thm4_555
python3 verify_thm4_555.py

echo "=== [4/5] Lemma 2 Diagnostic (T_56_r1 d2 5-6-5: 1,719/1,719 in L(v6)) ==="
g++ -O3 -std=c++17 -o diagnose_d2_1719 diagnose_d2_1719.cpp
./diagnose_d2_1719

echo "=== [5/5] Theorem 5 (No distance-2 5-6-5 / diamond 5-5: 425,093/425,093 + 4,603/4,603) ==="
g++ -O3 -std=c++17 -o export_thm5_d2 export_thm5_d2.cpp
./export_thm5_d2
g++ -O3 -std=c++17 -o verify_thm5_independent verify_thm5_independent.cpp
./verify_thm5_independent
g++ -O3 -std=c++17 -o check_v11_pinched check_v11_pinched.cpp
./check_v11_pinched
python3 verify_thm5_d2.py

echo "=== ALL THEOREMS AND INDEPENDENT VERIFIERS PASSED ==="
