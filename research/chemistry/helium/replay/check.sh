set -eu
ulimit -s 65536
export LEAN_PATH=".:${LEAN_PATH:-}"
for f in HeliumStatement HeliumReduction HeliumComparison HeliumSpectrum HeliumOverlap HeliumExchangeStep HeliumExistence HeliumTheorem; do
  date -u
  echo "Checking $f"
  lean -j1 -DElab.async=false -DautoImplicit=false -o "$f.olean" "$f.lean"
done
date -u
