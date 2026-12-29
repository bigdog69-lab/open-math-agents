"""Verify a whole half-line of dimensions from a compact integer certificate.

Run Python with assertions enabled. No solver, generated caches or external
problem instances are used. See ../TwentyTwoParticles.md for the proof.
"""
from rayharm import *
from pathlib import Path
import raygram,raynull
import gzip,json,hashlib,gc
if not __debug__:
    raise RuntimeError("assertions must be enabled")

def digest(blocks):
    h=hashlib.sha256()
    for r,diag,A in blocks:
        h.update(json.dumps([int(r),[int(v)for v in diag],len(A)],separators=(',',':')).encode()+b'\n')
        for B in A:
            h.update((' '.join(str(int(x)) for x in B.entries())+'\n').encode())
    return h.hexdigest()

def formblocks(a,cert):
    yield from fixed(a,cert['fixed'])
    print("  fixed Fischer tests regenerated",flush=True)
    for mode,plan in cert['complements']:
        yield from complemented(a,mode,plan)
        print("  complementary slot",mode,"regenerated",flush=True)
    yield from scalars(a)

def checked_blocks(a,cert):
    n=len(kept(a))
    # The artificial column in the rank proof must be independent. This
    # verification needs just a nonzero annihilator at each integer d=34+2h.
    X=cert['null']
    idx=cert['distinguished']
    assert X and all(raygram.ints(row)and len(row)==n for row in X)
    assert X[0][idx]!=0 and all(row[idx]*X[0][idx]>=0 for row in X)
    def nsamples(degree):
        vals=[[comb(h,i)for i in range(len(X))]for h in range(len(X)+degree)]
        return (fmpz_mat(vals)*fmpz_mat(X)).transpose()
    nsamples=cache(nsamples)
    blocks=[]
    for key,r,A in formblocks(a,cert):
        assert type(r)is int and r>=1 and A
        t=r*(r+1)//2
        assert all(W.ncols()==n and W.nrows()==t for W in A)
        # At h=0,...,deg(X)+deg(block), test B(2h) X(h)=0.
        S=nsamples(len(A)-1)
        W=[Z*S for Z in A]
        for j in range(S.ncols()):
            for i in range(t):
                z=0
                for R in reversed(W):
                    z=z*(2*j)+R[i,j]
                assert z==0,(key,"annihilator")
        deg=[]
        for l,(i,j) in enumerate(inds(r)):
            if i==j:
                dd=max((k for k,Z in enumerate(A)if any(Z[l,c]for c in range(n))),default=-1)
                assert dd>=0
                deg.append(dd)
        blocks.append((r,deg,A))
    assert key=='goal' and blocks[-1][0]==1
    assert digest(blocks)==cert['digest']
    print("Reconstructed",len(blocks),"blocks on",n,"variables. Annihilator identities passed.",flush=True)
    return blocks

def verify(path):
    cert=json.loads(gzip.decompress(path.read_bytes()))
    p,q=cert['p'],cert['q']
    assert raygram.ints([p,q]) and p>=3 and p<=q and p%2==q%2==1 and 2*p+q<=34
    assert path.name==f'{p}-{q}.json.gz'
    print("Checking",path.name,flush=True)
    a=Moment(p,q,34)
    blocks=checked_blocks(a,cert)
    A,D,w=raygram.polynomial(blocks,cert)
    del blocks
    gc.collect()
    print("Map width",w,"plus 1. Degree",len(A)-1,flush=True)
    raynull.proof_charts(A,D,cert)
    raygram.gram_proof(A,D,cert['level'])
    print("PASS",p,q,"at every even dimension >= 34",flush=True)

if __name__=='__main__':
    if len(sys.argv)<2:raise SystemExit("provide one or more *.json.gz files")
    for file in sys.argv[1:]:
        verify(Path(file))
        gc.collect()
