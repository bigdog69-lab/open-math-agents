#!/usr/bin/env bash
# Finite calculations accompanying Orders.pdf. Start in this directory.
set -euo pipefail
unset PYTHONOPTIMIZE PYTHONPATH
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
compiler=${CXX:-c++}
flags=(-std=c++17 -O3 -march=native -Wall -Wextra -pedantic)
python3 -c 'import sys; assert __debug__ and sys.version_info >= (3,10)'
verify() {
    cmp "$work/$1" "$1"
    cat "$1"
}
python3 -I witness.py > "$work/C294.log"
verify C294.log
python3 witness.py --construct > "$work/C294.txt"
cmp "$work/C294.txt" C294.txt
python3 layercheck.py > "$work/layercheck.log"
verify layercheck.log
python3 metrics.py > "$work/metrics.log"
verify metrics.log
"$compiler" "${flags[@]}" -o "$work/ip" ip.cc
python3 ipcaps.py | "$work/ip" > "$work/ipr"
python3 isolation.py "$work/ipr" > "$work/isolation.log"
verify isolation.log
"$compiler" "${flags[@]}" -o "$work/replay" all.cpp
python3 marked.py | "$work/replay" | tee "$work/all.log"
cmp "$work/all.log" all.log
python3 totals.py "$work/all.log" > "$work/totals.log"
verify totals.log
echo 'PASS. All finite calculations reproduced.'
