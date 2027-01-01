#!/bin/bash
# Run from this directory. Output is in a fresh temporary directory.
set -eu -o pipefail
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
compiler=${CXX:-g++}
case "${1:-quick}" in
  quick)
    python3 -B bounds.py
    "$compiler" -O3 -Wall -Wextra -std=c++17 stress.cpp -o "$work/stress"
    "$work/stress" 200000
    "$compiler" -O3 -Wall -Wextra -std=c++17 compare.cpp -o "$work/compare"
    "$work/compare"
    ;;
  census)
    tool=${GENG:-nauty-geng}
    "$compiler" -O3 -Wall -Wextra -std=c++17 audit.cpp -o "$work/audit"
    for n in $(seq 4 13); do
        printf '%s ' "$n"
        "$tool" -C -d3 -D4 -q "$n" | "$work/audit"
    done
    printf '14-triangle-free '
    "$tool" -Ct -d3 -D4 -q 14 | "$work/audit"
    "$compiler" -O3 -Wall -Wextra -std=c++17 stress.cpp -o "$work/stress"
    "$work/stress" 1000000
    ;;
  at4)
    test "$#" -eq 2
    hash=$(gzip -dc "$2" | sha256sum | cut -c1-64)
    test "$hash" = 8f9f3d3d4d56fa96c934f0c50912cf71f78110bbe3b6df9c1e12ba3dd8b97887
    "$compiler" -O3 -Wall -Wextra -std=c++17 at4.cpp -o "$work/at4"
    python3 -B at4.py "$2" | "$work/at4" > "$work/table"
    gzip -dc at4-results.txt.gz | cmp - "$work/table"
    python3 -B summarize.py "$work/table"
    ;;
  *) exit 2;;
esac
