# Cubic Wiener comparisons

See [the argument](proof.md) for the order-44 result. The earlier +36 bounds for 40 and 42 are due to The Omega Institute (trureturing, PrizmicOrder40Bound and PrizmicOrder42Bound). We use explicit graphs at all three orders. We found the three graphs by an independent edge-exchange search. Each numbered file lists the neighbors of every vertex in order, starting at zero.

Run `python3 verify.py` to recompute every distance by breadth-first search and compare the packed routing data. Run `lean CubicWitness.lean` with Lean 4.33.1 to certify the three upper bounds in the standalone model. The lower bound uses a separate mathematical argument.
