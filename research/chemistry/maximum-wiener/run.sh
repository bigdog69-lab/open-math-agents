#!/usr/bin/env bash
# Replay the finite part of the unbounded-length argument.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
python3 -B -c 'import sys; assert __debug__ and sys.version_info>=(3,10)'
"${CXX:-c++}" -std=c++17 -O3 -pedantic -Wall -Wextra test.cpp -o "$d/test"
python3 -B cases.py | "$d/test" "$d/direct-counts" > "$d/direct"
cmp checks.txt "$d/direct"
cat "$d/direct"
python3 -B inside.py > "$d/catalog"
cmp catalog.txt "$d/catalog"
tail -n 1 "$d/catalog"
python3 -B balls.py "$d/inner-counts" > "$d/inner"
cmp "$d/direct" "$d/inner"
cmp "$d/direct-counts" "$d/inner-counts"
echo "PASS. Both constructions give the same complete counts by rim type, order and Wiener index."
wc -l < "$d/direct-counts"
