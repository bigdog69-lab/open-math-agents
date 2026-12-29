"""Emit the 166 Klein tables. Each label is the index among pentagonal
faces in the order obtained by analyze.dual. Orbit labels run from 0 to 3.
"""
from cages import *
def vec(z):
    return '(v '+' '.join(map(str,z))+')'
def generate(data,destination):
    src="""import KleinFour

/-! Normalized tables of the rotation-symmetric cases in the sample.
The first two integers record order and one-based index in the planar code file.
The third integer records the claimed minimum. The six vectors are a, b, c, p, q, r.
-/
namespace RotationTables
open KleinSites Klein

def v (a b c d : ℕ) : Row
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

structure Line where
  n : ℕ
  idx : ℕ
  value : ℕ
  w : Table

def sample : List Line := [
"""
    rows=[]
    print('order\tindex\tminimum\tA\tB\tC')
    for line in (base/'samples.txt').read_text().splitlines():
        code,name=line.split()
        path=data/name
        assert sha256(path.read_bytes()).hexdigest()==code
        for i,g in enumerate(parse(path),1):
            d,f=dual(g)
            pent=[j for j,r in enumerate(d) if len(r)==5]
            w=distances(d,pent)
            orb=klein([s for sign,s in induced(g,f,pent) if sign==1],w)
            if not orb:continue
            a,b,c=orb
            def aligned(x):
                s=min(range(4),key=lambda j:w[x[j]][c[0]])
                return [x[j^s] for j in range(4)]
            a,b=aligned(a),aligned(b)
            def row(x,y):
                t=[w[x[0]][j]for j in y]
                assert all(w[h][k]==t[u^v]for u,h in enumerate(x)for v,k in enumerate(y))
                return vec(t)
            phi,_=profile(d)
            print(len(g),i,phi,*[','.join(map(str,l))for l in (a,b,c)],sep='\t')
            data6=' '.join(row(x,y)for x,y in [(a,a),(b,b),(c,c),(b,c),(c,a),(a,b)])
            rows.append(f'  ⟨{len(g)}, {i}, {phi}, ⟨'+data6.replace(') (','), (')+'⟩⟩')
    assert len(rows)==166
    src+=',\n'.join(rows)+"""]

def good (r : Line) := Normal r.w ∧ 2 * half r.w = r.value
instance (r : Line) : Decidable (good r) := by unfold good Normal; infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem checked : sample.all (fun r => decide (good r)) = true := by decide +kernel

theorem all_minima (r : Line) (hr : r ∈ sample) :
    IsLeast {z | ∃ m, Perfect m ∧ pairsCost (price r.w) m = z} r.value := by
  have hh : good r := of_decide_eq_true (List.all_eq_true.mp checked _ hr)
  rw [← hh.2]
  exact Klein.matching_formula _ hh.1

end RotationTables
"""
    Path(destination).write_text(src)
if __name__=='__main__':generate(Path(sys.argv[1]),sys.argv[2])
