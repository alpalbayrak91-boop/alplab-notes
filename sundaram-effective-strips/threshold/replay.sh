#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin:$PATH"
if [[ -d "$PWD/.lake/packages/mathlib" ]]; then export PACKAGES="${PACKAGES:-$PWD/.lake/packages}"; fi
packages=${PACKAGES:-"$HOME/lean_sandbox/.lake/packages"}
rev=$(git -C "$packages/mathlib" rev-parse HEAD)
test "$rev" = 6ebcce37335bcb6bca64596e5d57bb3035648030
echo "Mathlib $rev"
lean --version
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp"
for dir in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$dir"; done
sha256sum SundaramArithmetic.lean
timeout 160s nice -n 15 lean -j1 --trust=0 -DwarningAsError=true -o "$tmp/SundaramArithmetic.olean" SundaramArithmetic.lean
timeout 150s nice -n 15 leanchecker -v SundaramArithmetic
echo 'PASS SundaramArithmetic'
