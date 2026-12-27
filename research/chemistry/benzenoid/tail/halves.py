"""Second winding calculation via pairs of paths of half the length.
This version uses vertical rays and a unary representation of the
crossing numbers. Standard Python 3.10 or later.
"""
from collections import Counter,defaultdict
from pathlib import Path

def paths(length,first):
    # Coordinates of the two colours have shifts (1/3,1/3), (2/3,2/3).
    # Only edges of type 1 cross integer vertical lines. For such a
    # crossing the horizontal line of the intersection is y + 1/2.
    stack=[(0,0,(-1,),())]
    while stack:
        x,y,path,cross=stack.pop()
        n=len(path)-1
        if n==length:
            yield (x,y),path[-1],cross
            continue
        step=1 if n%2 else -1
        for d in ((first,) if not n else (0,1,2)):
            if d==path[-1]:continue
            nx=x+step*(d==1)
            ny=y+step*(d==2)
            more=((max(x,nx),y,step),) if d==1 else ()
            stack.append((nx,ny,path+(d,),cross+more))

def labels(length,first,ids):
    out=defaultdict(lambda:[Counter(),Counter(),Counter()])
    for end,last,cross in paths(length,first):
        c=Counter()
        for i,j,s in cross:
            for k in range(-length//2,j+1):
                c[i,k]+=s
        # Unary coordinates have |a-b| different bits. Separate strips
        # represent positive and negative values. Any common baseline
        # for open paths cancels upon closing one by the other.
        f=0
        for (i,k),n in c.items():
            for level in range(abs(n)):
                f|=1<<ids.setdefault((i,k,n>0,level),len(ids))
        out[end][last][f]+=1
    return out

def count(n):
    ids={}
    a=labels(n//2,0,ids)
    b=labels(n//2,1,ids)
    hist=Counter()
    for end in a.keys() & b.keys():
        for i,aa in enumerate(a[end]):
            for j,bb in enumerate(b[end]):
                if i==j:continue
                for s,u in aa.items():
                    for t,v in bb.items():
                        hist[(s^t).bit_count()]+=u*v
    # Fix a starting colour and the ordered distinct first and final
    # edges. Rotation, reflection and colour exchange give twelve choices.
    return [n,12*sum(hist.values()),12*sum(k*k*v for k,v in hist.items()),max(hist,default=0)]

if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions')
    path=Path(__file__).with_name('walks.txt')
    records=[list(map(int,line.split())) for line in path.read_text().splitlines()]
    assert len(records)==7
    for n,record in zip(range(8,33,4),records):
        row=count(n)
        print(*row,flush=True)
        assert row==record
