#!/usr/bin/env bash
# Exact disc enumeration, capped-tube comparisons, and example checks.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LC_ALL=C
unset PYTHONOPTIMIZE
python3 -B -c 'assert __debug__; import sys; assert sys.version_info >= (3,10)'
"${CXX:-c++}" -std=c++17 -Wall -Wextra -pedantic -O3 collision.cpp -o "$out/compare"
for pair in 5-5 7-7 5-10 8-8 9-9; do
  p=${pair%-*}
  q=${pair#*-}
  python3 -B ports.py "$p" "$q" | "$out/compare" --verbose > "$out/check-$pair.txt"
  cmp "check-$pair.txt" "$out/check-$pair.txt"
  tail -n 1 "$out/check-$pair.txt"
done
python3 -B independent.py > "$out/independent.txt"
cmp independent.txt "$out/independent.txt"
cat "$out/independent.txt"
