#!/usr/bin/env bash
set -euo pipefail
# Pure-Init Lean 4 (no Mathlib) + Python brute-force verification suite for:
#   Arbitrarily Large 2-Connected Cubic Graphs Without Cycles of Length Divisible by k (k >= 5)
# Tested toolchain: leanprover/lean4:v4.37.0-rc1
# Requirements: lean, python3, sha256sum

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

echo "== 1. SHA-256 integrity check =="
sha256sum -c SHA256SUMS.txt

echo "== 2. Independent Python brute-force cycle-spectrum check (30 explicit graphs) =="
python3 verify_chains_30.py kaba

echo "== 3. Clean-room Pure-Init Lean 4 compilation (29 modules, zero Mathlib) =="
LEAN_BIN="${LEAN_BIN:-lean}"
"$LEAN_BIN" --version
BUILD_DIR="$(mktemp -d)"
trap 'rm -rf "$BUILD_DIR"' EXIT
cp -r "$DIR/KolL" "$BUILD_DIR/KolL"
export LEAN_PATH="$BUILD_DIR"

MODS=(
  Tanim
  Ifade
  T31
  T33
  T34
  T35
  T37
  T38
  Ifade2
  T32
  K9
  K10
  M0
  KilitT32
  KilitK9
  KilitK10
  KilitM0
  CizgeTanim
  CizgeIfade
  LA05a
  LA05b
  LA05c
  KilitLA05a
  KilitLA05b
  KilitLA05c
  SomutIfade
  SomutM0
  KilitSomutM0
  KalibrasyonK4
)

for m in "${MODS[@]}"; do
  t_start=$(date +%s)
  "$LEAN_BIN" --root="$BUILD_DIR" -o "$BUILD_DIR/KolL/${m}.olean" "$BUILD_DIR/KolL/${m}.lean"
  t_end=$(date +%s)
  echo "  OK KolL/${m}.lean ($((t_end - t_start))s)"
done

echo "== 4. Fail-closed axiom whitelist audit ([propext, Classical.choice, Quot.sound] only) =="
AX_OUT="$("$LEAN_BIN" --root="$BUILD_DIR" --stdin << 'AXEOF'
import KolL.KilitM0
import KolL.KilitLA05a
import KolL.KilitLA05b
import KolL.KilitLA05c
import KolL.KilitSomutM0
import KolL.KalibrasyonK4
#print axioms KolL.kilit_M0
#print axioms KolL.kilit_LA05a
#print axioms KolL.kilit_LA05b
#print axioms KolL.kilit_LA05c
#print axioms KolL.kilit_SomutM0
#print axioms KolL.kilit_SomutM0_N
#print axioms KolL.k4_basit
#print axioms KolL.k4_kubik
#print axioms KolL.k4_ikiBaglantili
#print axioms KolL.k4_cevrim3_var
#print axioms KolL.k4_cevrim4_var
#print axioms KolL.k4_cevrim5_yok
AXEOF
)"
printf '%s\n' "$AX_OUT"
AX_DATA="$AX_OUT" python3 - << 'PY'
import os, re, sys
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
lines = [ln.strip() for ln in os.environ["AX_DATA"].splitlines() if ln.strip()]
seen = 0
for ln in lines:
    if re.fullmatch(r"'[^']+' does not depend on any axioms", ln):
        seen += 1
        continue
    m = re.fullmatch(r"'[^']+' depends on axioms: \[(.*)\]", ln)
    if not m:
        sys.stderr.write(f"ERROR: Unexpected axiom output line: {ln}\n")
        sys.exit(1)
    seen += 1
    for ax in [x.strip() for x in m.group(1).split(",") if x.strip()]:
        if ax not in ALLOWED:
            sys.stderr.write(f"ERROR: Disallowed axiom: {ax}\n")
            sys.exit(1)
if seen != 12:
    sys.stderr.write(f"ERROR: Expected 12 theorem axiom reports, got {seen}\n")
    sys.exit(1)
PY

MODE_ARG="${1:-}"
if [[ "$MODE_ARG" == "--multi-kernel" ]]; then
  echo "== 5. Multi-kernel replay (leanexport + lake check --paranoid) =="
  TB="$(dirname "$(command -v "$LEAN_BIN")")"
  "$TB/leanexport" KolL.KilitSomutM0 -- KolL.kilit_SomutM0 KolL.kilit_SomutM0_N > "$BUILD_DIR/somut_m0.ndjson"
  lake check --from-export="$BUILD_DIR/somut_m0.ndjson" --paranoid
fi

echo "VERIFICATION PASSED: 29/29 Pure-Init Lean 4 modules compiled, 30/30 Python graph checks clean, 12/12 axiom checks strictly standard."
