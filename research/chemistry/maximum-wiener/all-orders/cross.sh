#!/usr/bin/env bash
# Independent interior-first construction of the cap catalogs.
set -euo pipefail
unset PYTHONOPTIMIZE PYTHONPATH
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B interior.py --isolated | tee "$work/innerip.log"
cmp "$work/innerip.log" innerip.log
python3 -B interior.py | tee "$work/interior.log"
cmp "$work/interior.log" interior.log
echo 'PASS. Both catalog comparisons reproduced.'
