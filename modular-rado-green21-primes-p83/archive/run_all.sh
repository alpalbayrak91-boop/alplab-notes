#!/usr/bin/env bash
set -euo pipefail

sha256sum -c SHA256SUMS.txt
g++ -O2 -std=c++17 -Wall -Wextra -Werror modular_rado_exact_solver.cpp -o modular_rado_exact_solver
python3 -O verify_modular_rado_p2_to_p89.py --dir . --solver ./modular_rado_exact_solver
rm -f modular_rado_exact_solver
