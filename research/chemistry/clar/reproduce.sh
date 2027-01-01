#!/bin/bash
# Use a temporary working directory. Run from this directory, assertions on.
set -euo pipefail
if [[ -n "${PYTHONOPTIMIZE:-}" ]];then echo "Please enable Python assertions";exit 2;fi
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
compiler=${CXX:-g++}
build () {
  "$compiler" -O3 -std=c++17 -Wall -Wextra "$1.cpp" -lgmpxx -lgmp -o "$work/$1"
}
quick () {
  build strips
  python3 -B direct.py "$work/strips" | tee "$work/direct.log"
  cmp "$work/direct.log" direct.log
  build boxes
  "$work/boxes" 3 5 |python3 -B certify.py 3 5 >"$work/sample"
  head -3 flakes.log | cmp - "$work/sample"
  for t in {1..8};do "$work/strips" "$t";done >"$work/small"
  head -8 strips.log | cmp - "$work/small"
  echo "PASSED exact short calculations"
}
flakes () {
  build boxes
  for a in {3..10}; do
    b=$((100/a))
    "$work/boxes" "$a" "$b" | python3 -B certify.py "$a" "$b"
  done >"$work/flakes.log"
  cmp "$work/flakes.log" flakes.log
  echo "PASSED 97 polynomial certificates"
}
tiers () {
  build strips
  for t in {1..13}; do "$work/strips" "$t";done >"$work/strips.log"
  cmp "$work/strips.log" strips.log
  echo "PASSED strip enumeration"
}
tops () {
  python3 -B tops.py |tee "$work/tops.log"
  cmp "$work/tops.log" tops.log
  echo "PASSED near-top coefficients"
}
case "${1:-quick}" in
  quick) quick;;
  flakes) flakes;;
  tiers) tiers;;
  tops) tops;;
  full) quick; tops; flakes; tiers;;
  *) echo 'Use quick, tops, flakes, tiers or full';exit 2;;
esac
python3 -B audit.py
