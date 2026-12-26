"""Necessary conditions for completing the outer graph of each candidate."""
from itertools import combinations
from cases import adjacency

STEMS = range(2,6)
LEAF = range(6,18)


class Formula:
    """Integer-labelled Boolean variables. A negative literal denotes negation."""
    def __init__(self):
        self.n = 0
        self.clauses = []

    def new(self):
        self.n += 1
        return self.n

    def add(self,*lits):
        self.clauses.append(lits)

    def thresholds(self,ls,k):
        # Return literals for "at least j true" for 1 <= j <= min(len(ls),k).
        # Each new output is a OR (x AND b), where a counts j at the
        # previous stage and b counts j-1. Unavailable a is false, b at j=1 true.
        prev = []
        for x in ls:
            cur = []
            for j in range(1,min(len(prev)+1,k)+1):
                a = prev[j-1:j]
                b = prev[j-2:j-1] if j>1 else []
                y = self.new()
                cur.append(y)
                if a:
                    self.add(-a[0],y)
                self.add(-x,*[-u for u in b],y)
                self.add(-y,*a,x)
                if b:
                    self.add(-y,*a,b[0])
            prev = cur
        return prev

    def atmost(self,ls,k):
        if k<0:
            self.add()
        elif k==0:
            for x in ls:
                self.add(-x)
        elif len(ls)>k:
            if k==1 and len(ls)<10:
                for x,y in combinations(ls,2):
                    self.add(-x,-y)
            else:
                self.add(-self.thresholds(ls,k+1)[k])

    def exactly(self,ls,k):
        if len(ls)<k:
            self.add()
            return
        z = self.thresholds(ls,k+1)
        if k>0:
            self.add(z[k-1])
        if k<len(ls):
            self.add(-z[k])

    def demand(self,ls,charges,can_miss):
        if can_miss:
            q = self.new()
            charges.append(q)
            self.add(*ls,q)
        else:
            self.add(*ls)

    def write(self,path):
        with open(path,"w",encoding="ascii") as f:
            f.write(f"p cnf {self.n} {len(self.clauses)}\n")
            for c in self.clauses:
                f.write(" ".join(map(str,c))+" 0\n")


def reach(ad,i,steps):
    q = {i}
    for _ in range(steps):
        q = q.union(*(ad[t] for t in q))
    return q


def structure(core):
    n = 18+len(core[0])
    V, OUT = range(n), range(18,n)
    ad = adjacency(core)
    vis = [reach(ad,i,3) for i in V]
    # All duplicates among length-two walks or walks ending at a neighbour
    # already present here persist in any completion.
    loss = sum(len(ad[i]&ad[j])-int(j not in ad[i] and bool(ad[i]&ad[j]))
               for i,j in combinations(V,2))
    budget = (2 if n==47 else 6) - loss - sum(36-len(vis[i]) for i in (0,1))
    budget -= sum(t not in vis[a] for a in STEMS for t in LEAF)
    need = {a:set(OUT)-vis[a] for a in STEMS}
    tags = {a:reach(ad,a,2)&set(OUT) for a in STEMS}
    deg = {i:4-len(ad[i]) for i in OUT}
    cap = {a:sum(deg[i] for i in tags[a])-len(need[a]) for a in STEMS}
    free = budget-sum(max(0,-x) for x in cap.values())
    return ad,vis,need,tags,deg,cap,free


def encode(core,strong):
    n = 18+len(core[0])
    V, OUT = range(n), range(18,n)
    f = Formula()
    ad,vis,need,tags,deg,cap,free = structure(core)
    if free<0:
        f.add()
        return f
    E = {u:{} for u in OUT}
    has_square = any(len(ad[i]&ad[j])>1 for i,j in combinations(V,2))
    for u,v in combinations(OUT,2):
        if min(deg[u],deg[v])==0 or ad[u]&ad[v]:
            continue
        # An edge whose ends are already three apart would close a square.
        # Skip this optimization if the fixed part already contains a square.
        if free<2 and v in vis[u] and not has_square:
            continue
        waste = 0
        for a in STEMS:
            fixed = int(u in tags[a] and v not in need[a])
            fixed += int(v in tags[a] and u not in need[a])
            waste += max(0,fixed-max(0,cap[a]))
        if waste<=free:
            E[u][v] = E[v][u] = f.new()
    for i in OUT:
        f.exactly(list(E[i].values()),deg[i])

    # Each label a gets a nonnegative allocation beyond its inevitable
    # shortfall max(0,-cap[a]). A surplus copy consumes the same allocation.
    budget = []
    for a in STEMS:
        charge = [f.new() for _ in range(free)]
        budget.extend(charge)
        missed,copies = [],[]
        base = max(0,-cap[a])
        for i in OUT:
            ls = [x for j,x in E[i].items() if j in tags[a]]
            if i not in need[a]:
                copies.extend(ls)
                continue
            f.demand(ls,missed,base+free)
            # Count extra incidences beyond the first.
            for t in range(2,min(len(ls),deg[i])+1):
                if t>max(0,cap[a])+free+1:
                    f.atmost(ls,t-1)
                    break
                z = f.new()
                copies.append(z)
                for c in combinations(ls,t):
                    f.add(*[-x for x in c],z)
        f.atmost(missed+[-x for x in charge],base+free)
        f.atmost(copies+[-x for x in charge],max(0,cap[a])+free)

    # A new path of length at most three between leaves must use
    # one new edge between two of their respective outer neighbours.
    for i,j in combinations(LEAF,2):
        if j in vis[i]:
            continue
        ls = [E[u][v] for u in sorted(ad[i]&set(OUT)) for v in sorted(ad[j]&E[u].keys())]
        f.demand(ls,budget,free)

    # Sort equal rows of the fixed incidence pattern by their adjacencies
    # to the nonempty blocks. See the lexicographic argument in the note.
    for i in range(18,n-1):
        j = i+1
        if ad[i]!=ad[j]:
            continue
        prefix = []
        for z in OUT:
            if not ad[z] or ad[z]==ad[i] or z not in E[i] or z not in E[j]:
                continue
            x,y = E[i][z],E[j][z]
            f.add(*prefix,x,-y)
            q = f.new()
            f.add(*prefix,-x,-y,q)
            f.add(*prefix,x,y,q)
            prefix = [-q]

    if strong:
        # Add the leaf-to-outer requirements. A newly possible path ends
        # either with one unknown edge or with two consecutive unknown edges.
        two = {}
        for i in LEAF:
            for j in OUT:
                ls = [x for k,x in E[j].items() if k in ad[i]]
                if ls:
                    q = f.new()
                    two[i,j] = q
                    f.add(-q,*ls)
                    for x in ls:
                        f.add(-x,q)
        for i in LEAF:
            known = reach(ad,i,2)
            for j in OUT:
                if j in vis[i]:
                    continue
                ls = []
                for k,x in E[j].items():
                    if k in known:
                        ls.append(x)
                    elif (i,k) in two:
                        q = f.new()
                        ls.append(q)
                        f.add(-q,x)
                        f.add(-q,two[i,k])
                f.demand(ls,budget,free)
    f.atmost(budget,free)
    return f
