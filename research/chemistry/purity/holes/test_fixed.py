from test_holes import verify, purity
from itertools import combinations
from math import comb
from random import Random

def partial(x,m):
    return {tuple(i for i in range(m) if i not in I)+tuple(i for i in I if i>=m):
            (a*(-1)**sum(m-1-i for i in I if i<m),b*(-1)**sum(m-1-i for i in I if i<m))
            for I,(a,b) in x.items()}

def fixed():
    cases=cuts=0
    rng=Random(2033)
    for n in range(1,9):
        for d in range(n,min(n+5,11)+1):
            for m in range(1,d+1):
                for p in range((m+1)//2, min(m,n)+1):
                    options=[I+J for I in combinations(range(m),p)
                                for J in combinations(range(m,d),n-p)]
                    if not options: continue
                    x={I:(rng.choice([-2,-1,1,2]),rng.randrange(4)) for I in rng.sample(options,min(len(options),16))}
                    y=partial(x,m)
                    w=n+m-2*p
                    assert all(len(I)==w for I in y)
                    B=[purity(y,j)for j in range(w+1)]
                    for k in range(n+1):
                        assert purity(x,k)==sum(comb(n-w,k-j)*B[j]for j in range(min(k,w)+1))
                    cases+=1
                    cuts+=n+1
    print(f"PASS. {cases} states with fixed occupations, {cuts} cut identities.")

if __name__ == "__main__":
    fixed()
