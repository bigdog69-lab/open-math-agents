#!/usr/bin/env bash
# Run inside the project Lean environment after building the merged R1.H2.R3.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
ulimit -s 65536
for module in Recurrence Digit Expand Valid Compact Derive H56to62 H63to67 H68to72 Verified72 Middle Through145; do
  printf 'Checking %s\n' "$module"
  lean -j1 -DElab.async=false -DautoImplicit=false -o "$module.olean" "$module.lean"
done
