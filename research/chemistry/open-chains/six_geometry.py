"""Necessary planar conditions for four putative obstructions to a lifted half-turn.

Each letter is a labelled point, and an atom XYZ means det(Y-X,Z-X)>0.
There is no general-position assumption. Unrelated labels may coincide.
"""
from itertools import combinations, product


class Incidence:
    def __init__(self, labels):
        self.names = labels
        self.clauses = []
        self.vars = {}
        self.reasons = []
        self.groups = []
        self.because = "Orientation"
        for a, b, c in combinations(labels, 3):
            self.new(a+b+c)
            self.new(a+c+b)
            self.clause(-self.area(a+b+c), -self.area(a+c+b))

    def new(self, word):
        assert word not in self.vars
        self.vars[word] = len(self.vars)+1
        return self.vars[word]

    def area(self, abc):
        a, b, c = abc
        assert len(set(abc)) == 3 and set(abc) <= set(self.names)
        return self.vars[min((abc, b+c+a, c+a+b), key=lambda s:self.names.index(s[0]))]

    def clause(self, *c):
        self.clauses.append(c)
        self.reasons.append(self.because)

    def eq(self, a, b):
        self.clause(-a,b)
        self.clause(a,-b)

    def chain(self, word):
        """Distinct points on one line in the indicated order."""
        self.because = "Order " + word
        for a,b,c in combinations(word,3):
            self.clause(-self.area(a+b+c))
            self.clause(-self.area(a+c+b))
            for t in self.names:
                if t not in word:
                    for u,v in [(a,b),(b,c)]:
                        for i,j,k,l in [(u,v,a,c),(v,u,c,a)]:
                            self.eq(self.area(i+j+t), self.area(k+l+t))

    def mirror(self, axis, pairs):
        """The reflection fixes each axis point, and exchanges the given pairs."""
        self.because = "Reflection " + axis
        sw = str.maketrans(''.join(pairs), ''.join(p[::-1] for p in pairs))
        for a,b,c in combinations(axis+''.join(pairs),3):
            for t in (a+b+c,a+c+b):
                self.eq(self.area(t), self.area(t[::-1].translate(sw)))

    def noncollinear(self, t):
        self.because = "Noncollinear " + t
        self.clause(self.area(t), self.area(t[::-1]))

    def separators(self, ab, cd):
        """Strict separators for two closed segments. A group means AND."""
        a,b = ab
        c,d = cd
        assert len(set(ab+cd)) == 4
        for t in (a+b,b+a):
            yield (self.area(t+c), self.area(t+d))
        for t in (c+d,d+c):
            yield (self.area(t+a), self.area(t+b))
        # If the four points are collinear, some member of OTU is off their line.
        for z in "OTU":
            if z not in ab+cd:
                for first, second in [(ab,cd),(cd,ab)]:
                    yield tuple(self.area(z+i+j) for i in first for j in second)

    def avoid(self, left, right):
        for ab,cd in product(left.split(), right.split()):
            self.because = "Avoid " + ab + " " + cd
            sel = []
            for j,g in enumerate(self.separators(ab,cd)):
                v = self.new(f'sep/{ab}/{cd}/{j}')
                sel.append(v)
                for p in g:
                    self.clause(-v,p)
            self.clause(*sel)

    def hits(self, left, right):
        self.because = "Meet " + left + " | " + right
        sel = []
        for ab,cd in product(left.split(), right.split()):
            key = f'meet/{ab}/{cd}'
            v = self.vars.get(key) or self.new(key)
            sel.append(v)
            for g in self.separators(ab,cd):
                self.clause(-v,*[-p for p in g])
        self.clause(*sel)

    def affine(self):
        """[bcd]+[adc]+[abd]+[acb]=0. A nonzero term requires one of opposite sign."""
        for a,b,c,d in combinations(self.names,4):
            self.because = "Affine " + a+b+c+d
            for r in (1,-1):
                t = (b+c+d,a+d+c,a+b+d,a+c+b)
                for x in t:
                    self.clause(-self.area(x[::r]),*[self.area(y[::-r]) for y in t if y!=x])

    def grassmann(self):
        """[zab][zcd]+[zac][zdb]+[zad][zbc]=0. Three products, same rule."""
        for z in self.names:
            for a,b,c,d in combinations(self.names.replace(z,''),4):
                self.because = "Pluecker " + z+a+b+c+d
                A,B,C,D,E,F = [(self.area(z+x),self.area(z+x[::-1]))
                                for x in (a+b,c+d,a+c,d+b,a+d,b+c)]
                for _ in range(3):
                    for i,j,k in product((0,1), repeat=3):
                        # AB positive implies CD or EF strictly negative
                        self.clause(-A[i],-B[i],C[j],D[j],E[k],F[k])
                        # AB negative implies CD or EF strictly positive
                        self.clause(-A[i],-B[1-i],C[j],D[1-j],E[k],F[1-k])
                    A,B,C,D,E,F = C,D,E,F,A,B


def setup(case):
    if case == 'far':
        # Here T simply names the intersection of UE with the axis.
        s = Incidence("OTUuEeWHh")
        s.noncollinear("OTU")
        s.chain("UTE")
        s.chain("uTe")
        s.mirror("OT", ("Uu","Ee"))
        s.avoid("OU UE","WH")
        s.avoid("Ou ue","Wh")
        s.hits("Ou uT","WH")
        s.hits("Te","WH")
        s.hits("OU UT","Wh")
        s.hits("TE","Wh")
        return s
    assert case in ('near','both0','both1')
    s = Incidence("OTUuEeFfLJVWH" if case=='near' else "OTUuEeFfLJVWwAaBbQP")
    s.noncollinear("OTU")
    for t in ("LOTJ","ULE","UJF","uLe","uJf"):
        s.chain(t)
    s.mirror("LOTJ", ("Uu","Ee","Ff"))
    if case == 'near':
        s.avoid("OT","VW WH")
        s.avoid("TV","WH")
        s.avoid("OU UE Ou uf","TV VW WH")
        for e in ("uL","Le","UJ","JF"):
            s.hits(e,"TV VW WH")
        return s
    s.noncollinear("VTW")
    for t in ("QVTP","WQA","WPB","wQa","wPb"):
        s.chain(t)
    s.mirror("QVTP", ("Ww","Aa","Bb"))
    s.avoid("OT","VW WA WB")
    s.avoid("TV","OU UE Ou uf")
    s.avoid("UE uf","OT")
    s.avoid("WA WB","TV")
    # Which of the two right tips occurs with E?
    d,e = ("A","B") if case=='both0' else ("B","A")
    s.avoid("OU UE","VW W"+d)
    s.avoid("Ou uf","VW W"+e)
    for r,i,j in (("TV VW W"+d,"Ou uL","Le"), ("TV VW W"+e,"OU UJ","JF")):
        s.hits(i,r)
        s.hits(j,r)
    for r,k in (("OT OU UE",d), ("OT Ou uf",e)):
        m = "Q" if k=="A" else "P"
        s.hits("Vw w"+m,r)
        s.hits(m+k.lower(),r)
    return s


def generate(case):
    s = setup(case)
    s.affine()
    s.grassmann()
    return s

