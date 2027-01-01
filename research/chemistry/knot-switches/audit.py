"""Short exhaustive regression for lifts.py, enumerating rooted oriented polygons."""
from collections import Counter
from lifts import construct, verify

origin=(0,0,0)
steps=[tuple(s*int(i==k) for i in range(3)) for s in (-1,1) for k in range(3)]


def loops(n):
    w=[origin]
    seen=set(w)
    def visit():
        v=w[-1]
        d=sum(map(abs,v))
        if len(w)==n:
            if d==1:
                yield w.copy()
            return
        if d>n-len(w)+1:
            return
        for a,b,c in steps:
            u=(v[0]+a,v[1]+b,v[2]+c)
            if u in seen:
                continue
            w.append(u)
            seen.add(u)
            yield from visit()
            seen.remove(u)
            w.pop()
    yield from visit()


def check(n,expected):
    sizes=Counter()
    for polygon in loops(n):
        f=construct(polygon)
        m,c,b,r=verify(f,all_signs=True)
        sizes[c]+=1
    assert sum(sizes.values())==expected
    print('length',n,'inputs',expected,'assignments',sum(k*2**c for c,k in sizes.items()),
          'by crossing count',dict(sorted(sizes.items())),flush=True)


if __name__=="__main__":
    for n,total in [(4,24),(6,264),(8,3312),(10,48240)]:
        check(n,total)
    print("PASS short polygons")
