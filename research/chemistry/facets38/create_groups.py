from tables import *
import spglib as sg

print("# Conventional settings. Hall number, short symbol and group order modulo Z^3")
print("# after the group number. Each generator is R (row major), then 12 times t.")
seen = set()
for i in range(1, 531):
    g = sg.get_spacegroup_type(i)
    if g.number in seen:
        continue
    seen.add(g.number)
    d = sg.get_symmetry_from_database(i)
    G = []
    for A, x in zip(d["rotations"], d["translations"]):
        t = tuple(int(round(12 * f)) for f in x)
        G.append((tuple(map(int, A.flat)), t))
    gen = []
    for op in G:
        if op not in group(gen):
            gen.append(op)
    for op in gen.copy():
        if op in group([g for g in gen if g != op]):
            gen.remove(op)
    assert group(gen) == set(G)
    print()
    print("group", g.number, i, g.international_short, len(G))
    for R, t in gen:
        print(*R, " ", *t)
assert seen == set(range(1, 231))
