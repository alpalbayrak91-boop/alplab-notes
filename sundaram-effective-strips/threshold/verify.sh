#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
for file in exact strips sharp_standalone; do
    timeout 120s nice -n 16 python3 -B "$file.py" > "$file.log"
done
timeout 150s nice -n 16 python3 -B strict.py v201 > strict.log
test "$(tail -1 strict.log)" = 'nonnegative layers 20426'
grep -q 'last n 18 count 12369' sharp_standalone.log
echo 'PASS analytic comparisons and finite row checks'
for file in jury_jm_patterns jury_sign_blocks; do
    timeout 120s nice -n 16 python3 -B "$file.py" > "$file.recheck"
    cmp "$file.recheck" "$file.txt"
done
echo 'PASS finite stress tests'
