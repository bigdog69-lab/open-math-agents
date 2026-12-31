#!/usr/bin/env bash
# Run from any directory. Use 'bash reproduce.sh quick' for a small test.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-all}
case "$mode" in quick|all) ;; *) echo 'use quick or all' >&2; exit 2;; esac
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
sha256sum --quiet -c SHA256SUMS.txt
check(){
    local file=$1
    shift
    "$@" >"$t/$file"
    cmp "$t/$file" "$file"
    printf 'PASS %s\n' "$file"
}
check examples.log python3 -B examples.py
check dirs.log python3 -B directions.py
check stairs.log python3 -B stairs.py
cxx=${CXX:-g++}
"$cxx" -std=c++17 -O3 census.cpp -o "$t/census"
"$t/census" 10 all >"$t/first"
head -n 9 all14.log >"$t/short"
cmp "$t/short" "$t/first"
printf 'PASS full census through 10\n'
if [[ "$mode" == all ]]; then
    "$cxx" -std=c++17 -O3 independent.cpp -o "$t/forward" -lgmpxx -lgmp
    check ind.log "$t/forward"
    check closed.log python3 -B return_test.py
    check all14.log "$t/census" 14 all
    check tree16.log "$t/census" 16 tree
fi
if command -v lean >/dev/null 2>&1; then
    lean -j1 -DautoImplicit=false -DElab.async=false Windows.lean
else
    echo 'Lean unavailable. To include the finite kernel checks install Lean 4.33.1.'
fi
