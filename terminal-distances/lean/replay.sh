#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin:$PATH"
if [[ -d "$PWD/.lake/packages/mathlib" ]]; then export PACKAGES="${PACKAGES:-$PWD/.lake/packages}"; fi
packages=${PACKAGES:-"$HOME/lean_sandbox/.lake/packages"}
want=6ebcce37335bcb6bca64596e5d57bb3035648030
test "$(git -C "$packages/mathlib" rev-parse HEAD)" = "$want"
echo "mathlib $want"
lean --version
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
for dir in "$packages"/*/.lake/build/lib/lean ; do LEAN_PATH="$LEAN_PATH:$dir"; done
export LEAN_NUM_THREADS=2
for t in $(cat modules); do
  echo "BEGIN $t"
  sha256sum "$t.lean"
  timeout 300s lean --trust=0 -DwarningAsError=true -j2 -o "$build/$t.olean" "$t.lean"
  timeout 220s leanchecker -v "$t"
  echo "PASS $t"
done
