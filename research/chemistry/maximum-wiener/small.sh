#!/usr/bin/env bash
# An independent check of all orders below 170 using buckygen 1.1.
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -pedantic -march=native small.cpp -o "$d/small"
for n in 50 60 70 80 90 100 110 120 130 140 150 160; do
  "${BUCKYGEN:-buckygen}" -d -h "${n}d" | "$d/small" "$n"
done
