"""Check the repeated FCC example in exact units of 1/(10000 sqrt(2))."""
from itertools import product, combinations

def require(c):
    if not c:
        raise ArithmeticError("periodic example mismatch")

def check():
    width=10
    side=width*10005
    sites=[p for p in product(range(width),repeat=3) if sum(p)%2==0]
    def physical(p):
        shift=-3 if p==(0,0,0) else 3 if p==(1,1,0) else 0
        return tuple(10005*x+(shift if i<2 else 0) for i,x in enumerate(p))
    x=list(map(physical,sites))
    nbr=[set() for _ in sites]
    for i,j in combinations(range(len(sites)),2):
        q=sum(min(abs(a-b),side-abs(a-b))**2 for a,b in zip(x[i],x[j]))
        require(q>=2*10000**2)
        if q<=2*10010**2:
            nbr[i].add(j)
            nbr[j].add(i)
    # The period is greater than three bond lengths. A triangle using
    # minimum-image edges cannot wind around the cell.
    require(side**2>9*2*10010**2)
    bonds=sum(map(len,nbr))//2
    degrees=[len(s) for s in nbr]
    shell=[sum(j in nbr[i] for i,j in combinations(s,2)) for s in nbr]
    require(len(x)==500 and bonds==2999)
    require(degrees.count(11)==2 and degrees.count(12)==498)
    require(shell.count(23)==4 and shell.count(24)==494)
    require(all(degrees[i]==12 or shell[i]==20 for i in range(len(x))))
    print('Periodic example: 500 sites, 2999 bonds, 2 deficient, 4 irregular full.',flush=True)

if __name__=='__main__':
    check()
