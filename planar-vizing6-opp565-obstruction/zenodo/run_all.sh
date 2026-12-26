#!/usr/bin/env bash
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "${HERE}"

TMP_WORK="$(mktemp -d "${TMPDIR:-/tmp}/vizing6_opp565_v2.XXXXXX")"
trap 'rm -rf "${TMP_WORK}"' EXIT

echo "=== [1/4] Verifying SHA256SUMS.txt ==="
sha256sum -c SHA256SUMS.txt

echo "=== [2/4] Compiling & running T_565_int C++17 orbit, Kempe-closure & reducer scanner ==="
g++ -O3 -std=c++17 -pthread -o "${TMP_WORK}/t565_int_scan" t565_int_c_reducibility_scan.cpp
"${TMP_WORK}/t565_int_scan" "$@"

echo "=== [3/4] Compiling & running all-65-partition |V'|<11 cap-maximal C++17 verifier ==="
g++ -O3 -std=c++17 -pthread -o "${TMP_WORK}/capmax_all65_verify" capmax_all65_v_lt_11_verify.cpp
"${TMP_WORK}/capmax_all65_verify"

echo "=== [4/4] Running independent Python verifier under python3 -O ==="
python3 -O verify_obstruction_and_pkg.py
