"""Replay proof by reverse unit propagation. No SAT solver needed."""
from pathlib import Path
import json

from six_geometry import generate


def require(cond):
    if not cond:
        raise ValueError("Invalid certificate")


def verify(formula, proof):
    first, trace = proof
    clauses = []
    for i in first:
        require(type(i) is int and 0 < i <= len(formula.clauses))
        clauses.append(set(formula.clauses[i-1]))
    for conclusion, hints in trace:
        require(all(type(k) is int and 0 < abs(k) <= len(formula.vars) for k in conclusion))
        false = set(conclusion)
        conflict = False
        for j in hints:
            require(type(j) is int and 0 <= j < len(clauses))
            remaining = clauses[j] - false
            if len(remaining) == 0:
                conflict = True
                break
            require(len(remaining) == 1)
            lit = next(iter(remaining))
            false.add(-lit)
        require(conflict)
        clauses.append(set(conclusion))
    require(clauses and not clauses[-1])
    return len(first), len(trace)


def check(case):
    f = generate(case)
    path = Path(__file__).resolve().with_name(case+".rup.json")
    with path.open("rt",encoding="ascii") as data:
        proof = json.load(data)
    premises, steps = verify(f,proof)
    print(f"{case}: contradiction verified. {premises} initial clauses, {steps} deductions.", flush=True)


if __name__ == "__main__":
    for name in ("far","near","both0","both1"):
        check(name)
