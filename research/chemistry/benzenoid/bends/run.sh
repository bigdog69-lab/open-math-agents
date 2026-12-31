#!/bin/sh
# Recompute sign tables in a fresh directory and compare the full transcripts.
set -eu
cd "$(dirname "$0")"
export FAST="${FAST:-0}"
case "$FAST" in 0|1|2) ;; *) echo 'Use FAST=0, 1 or 2' >&2; exit 1 ;; esac
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
cp ./*.py "$d/"
if [ "$FAST" != "0" ]; then
    "${CXX:-g++}" -O3 -Wall -Wextra -fPIC -std=c++17 -shared leading.cpp \
        -lgmpxx -lgmp -o "$d/libminors.so"
fi
run() {
    log=$1.txt
    shift
    printf 'Checking %s\n' "$log"
    (cd "$d" && python3 -B "$@") > "$d/$log" || { tail -5 "$d/$log" >&2; exit 1; }
    cmp "$log" "$d/$log"
    tail -1 "$log"
}
run entries entries.py
run special special.py
run coverage coverage.py
run far far.py
run mixed triples.py mixed
run straight triples.py straight
run ordinary steps.py ordinary
run half steps.py half
printf 'PASS. Reproduced the sign tables for 45696 generator pairs.\n'
