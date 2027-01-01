#!/usr/bin/env bash
# Run from the directory containing this file. Never overwrite the reference logs.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LC_ALL=C
umask 077
run=$(mktemp -d)
trap 'rm -rf -- "$run"' EXIT
flags=(-std=c++17 -O3 -Wall -Wextra -fno-sanitize-recover=all)
case "${1:-audit}" in
  basic) flags+=(-fsanitize=signed-integer-overflow);;
  audit) flags+=(-DAUDIT -fsanitize=signed-integer-overflow);;
  sanitize) flags+=(-DAUDIT -O2 -fsanitize=undefined);;
  *) echo 'Use basic, audit or sanitize' >&2; exit 2;;
esac
python3 -B tables.py >"$run/groups.log"
diff -u groups.log "$run/groups.log"
"${CXX:-g++}" "${flags[@]}" check.cpp -o "$run/check"
run_part() {
    local n=$1 kind=$2 neighbors=16
    case "$n-$kind" in
       98-general) neighbors=22;;
       167-general) neighbors=14;;
       213-general|230-general|*-fixed) neighbors=15;;
    esac
    python3 -B domains.py "$n" "$kind" >"$run/input"
    "$run/check" 56 16 "$neighbors" 30000 <"$run/input"
}
{
    for n in 70 88 92 98 122 142 167 178 180 198 205 206 213 220 230; do
        run_part "$n" general
    done
    for n in 142 198 205 206 213 220 230; do
        run_part "$n" fixed
    done
} | tee "$run/counts.log"
diff -u counts.log "$run/counts.log"
python3 -B totals.py "$run/counts.log"
python3 -B example.py >"$run/example.log"
diff -u example.log "$run/example.log"
echo 'Verified exact 38-facet cell'
