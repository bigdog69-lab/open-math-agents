"""List connected unions of hexagons up to all lattice isometries.

The generation includes holed polyhexes. Filtering happens only after
each order has been generated. Output is suitable for the cover checker.
"""
import argparse
from pathlib import Path
from collections import Counter

DELTA = ((1,0),(1,-1),(0,-1),(-1,0),(-1,1),(0,1))

def orbit(shape):
    x = list(shape)
    for _ in range(6):
        for side in [x, [(b,a) for a,b in x]]:
            lo, mid = min(side)
            yield tuple(sorted((a-lo,b-mid) for a,b in side))
        x = [(a+b,-a) for a,b in x]

def grow(shapes):
    result = set()
    seen = set()
    for shape in shapes:
        candidates = {(a+u,b+v) for a,b in shape for u,v in DELTA}
        candidates.difference_update(shape)
        for point in candidates:
            trial = shape+(point,)
            lo,mid = min(trial)
            tag = tuple(sorted((a-lo,b-mid) for a,b in trial))
            if tag in seen:
                continue
            images = list(orbit(trial))
            seen.update(images)
            result.add(min(images))
    return result

def profile(shape):
    cells = set(shape)
    adj = sum((a+u,b+v) in cells for a,b in shape for u,v in DELTA[:3])
    triples = sum((a+u,b+v) in cells and (a+x,b+y) in cells for a,b in shape
                  for u,v,x,y in ((1,0,0,1),(1,0,1,-1)))
    # Euler characteristic of the closed union is cells - adj + triples.
    holes = 1-len(cells)+adj-triples
    assert holes >= 0
    return holes,triples

def outside(shape):
    a = min(x for x,y in shape)-1
    b = max(x for x,y in shape)+1
    c = min(y for x,y in shape)-1
    d = max(y for x,y in shape)+1
    unfilled = {(x,y) for x in range(a,b+1) for y in range(c,d+1)}
    unfilled.difference_update(shape)
    queue = [(a,c)]
    unfilled.remove(queue[0])
    for x,y in queue:
        for u,v in DELTA:
            z=x+u,y+v
            if z in unfilled:
                unfilled.remove(z)
                queue.append(z)
    return not unfilled

def run(limit,directory):
    shapes={((0,0),)}
    directory.mkdir(parents=True,exist_ok=True)
    print('hexagons all_polyhexes hole_free none_interior with_interior',flush=True)
    for n in range(1,limit+1):
        if n>1:
            shapes=grow(shapes)
        counts = Counter()
        with (directory/f'order{n}.txt').open('w') as output:
            for shape in sorted(shapes):
                holes,inside=profile(shape)
                assert outside(shape)==(holes==0)
                if holes:
                    continue
                counts[inside]+=1
                print(n, *(c for site in shape for c in site),file=output)
        print(n,len(shapes),sum(counts.values()),counts[0],sum(counts.values())-counts[0],flush=True)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Please enable Python assertions")
    p=argparse.ArgumentParser()
    p.add_argument('max_order',type=int)
    p.add_argument('directory',type=Path)
    args=p.parse_args()
    run(args.max_order,args.directory)
