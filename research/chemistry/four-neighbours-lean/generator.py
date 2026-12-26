"""Construct explicit Lean proof terms from a tree of radial subdivisions."""
from dataclasses import dataclass
from array import array
from pathlib import Path
import sys
def pack(v,k):
 w=0
 for a in reversed(list(v)):
  assert 0<=a<2**k
  w=(w<<k)+a
 return hex(w)
def table(case):
 r=iter(map(int,Path(case+'.tbl').read_text().split()))
 n,w,h,m,q=[next(r) for _ in range(5)]
 a=[tuple(next(r) for _ in range(4)) for _ in range(w)]
 g=list(r)
 assert len(g)==w*w
 return n,w,h,m,q,a,g
def defs(case):
 n,w,h,m,q,a,g=table(case)
 lo=pack((x[0] for x in a),12)
 hi=pack((x[1] for x in a),12)
 children=pack((i for x in a for i in x[2:]),8)
 gaps=pack(g,17)
 return f'def sphereTable : Table := ⟨{w},\n  {lo},\n  {hi},\n  {children},\n  {gaps}⟩\n'

def combine_rows(pairs):
 if len(pairs)==1:return pairs[0][1]
 k=len(pairs)//2
 return f'(rows_join {combine_rows(pairs[:k])} {combine_rows(pairs[k:])})'
def provedTable(case,batch=8):
 n,w,h,m,q,a,g=table(case)
 pairs=[]
 src=defs(case)+'\n'
 for i in range(0,w,batch):
  k=min(batch,w-i);name=f'block{i}'
  src+=f'''set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
theorem {name} : rows sphereTable {i} {k} := rows_ok (by decide +kernel)
'''
  pairs.append((i,name))
 src+='\nset_option maxHeartbeats 3000000 in\ntheorem validData : valid sphereTable :=\n  validate (by decide +kernel) '+combine_rows(pairs)+'\n'
 return src

@dataclass(slots=True)
class Tree:
    w: int
    depth: int
    bits: int
    code: int
    move: int=-1
    left: object=None
    right: object=None

def parse(case,k,batch):
    n,width,h,cap,q,interval,_=table(case)
    assert width<=256
    src=array('H')
    src.frombytes(Path(f'{case}{k}.cert').read_bytes())
    if sys.byteorder=='big':src.byteswap()
    it=iter(src)
    def read(w):
        t=next(it)
        if t & 32768:
            mask=t-32768
            assert 0<mask<1<<n
            return Tree(w,1,n+1,mask<<1)
        if t & 16384:
            r=t-16384
            assert 2<=r<=n
            idx=[next(it) for _ in range(r)]
            assert max(idx)<n
            tail=(r-1)+sum(v<<(4*i+4) for i,v in enumerate(idx))
            return Tree(w,1,n+1+4*(1+r),tail<<(n+1))
        assert t<1024
        if t>=n:
            assert t&31 in (12,13,14,15)
            if (t&31)==15:return Tree(w,1,10,31+((t>>5)<<5))
            return Tree(w,1,5,2*t+1)
        pos=8*t
        b=(w>>pos)&255
        u,v=interval[b][2:]
        assert u!=b and v!=b
        left=read(w+((u-b)<<pos))
        right=read(w+((v-b)<<pos))
        bits=5+left.bits+right.bits
        height=max(left.depth,right.depth)+1
        if bits<=batch and left.move<0 and right.move<0:
            return Tree(w,height,bits,(2*t+1)+(left.code<<5)+(right.code<<(left.bits+5)))
        return Tree(w,height,bits,-1,t,left,right)
    root=read(0)
    assert next(it,None) is None
    return root

def config(case,k):
    n,w,h,cap,q,*_=table(case)
    limits=[0,28,39,46,256] if n==11 else [0,31,44,64,256]
    return f'def cfg : Config := ⟨{cap}, {q}, {h}, {limits[k-1]}, {limits[k]}⟩\n'
def rules(case,k,batch,limit=None):
    n=table(case)[0]
    root=parse(case,k,batch)
    terms=[]
    def visit(t):
        if limit and len(terms)>=limit:return None
        sig=f'safe {n} sphereTable cfg {hex(t.w)}'
        if t.move<0:
            datum=hex((1<<t.bits)+t.code)
            rhs=f'checked (by decide) validData {t.depth} {datum} (by decide +kernel)'
        else:
            a,b=visit(t.left),visit(t.right)
            if a is None or b is None:return None
            rhs=f'safe_split validData {t.move} (by decide) {a} {b}'
        name=f'p{len(terms)}'
        terms.append(f'theorem {name} : {sig} :=\n  {rhs}\n')
        return name
    last=visit(root)
    print('Section',case,k,root.depth,root.bits,'bits',len(terms),'theorems',last,flush=True)
    return terms,last
def build(case,k,batch,limit=None):
    terms,last=rules(case,k,batch,limit)
    n=table(case)[0]
    text=config(case,k)+'\n'
    for s in terms:
        if 'checked' in s:
            text+='set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 4000 in\n'
        text+=s+'\n'
    if last:text+=f'theorem excludes : ∀ x b : Fin {n} → ℕ, candidate cfg x b → False :=\n  safe_all validData (by decide +kernel) {last}\n'
    return text,last

def small():
    Path('TableSmall.lean').write_text('import Validate\nnamespace RingsCheck.Small\n'+provedTable('A',7)+'\n#print axioms validData\nend RingsCheck.Small\n')
    for k in range(1,5):
        name=f'GroupA{k}'
        ns='RingsCheck.Small.'+name
        txt,_=build('A',k,12000)
        Path('Small'+str(k)+'.lean').write_text('import Tree\nimport TableSmall\nnamespace '+ns+'\n'+txt+'\n#print axioms excludes\nend '+ns+'\n')

def namespace(c):
    return 'RingsCheck.Small' if c=='A' else 'RingsCheck'
def options(s):
    return ('set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 4000 in\n' if 'checked' in s else '')+s+'\n'
def export(c,k,batch,limit):
    name=f'{c}{k}'
    space=namespace(c)+'.Group'+name
    n=table(c)[0]
    root=parse(c,k,batch)
    pieces=[]
    def save(name,imports,body):
        text=''.join('import '+i+'\n' for i in imports)+'\nnamespace '+space+'\n\n'+body+'\nend '+space+'\n'
        Path(name+'.lean').write_text(text)
    base='Root'+name
    save(base,['Tree','Table'+c],config(c,k))
    def part(t,acc):
        sig=f'safe {n} sphereTable cfg {hex(t.w)}'
        if t.move<0:
            datum=hex((1<<t.bits)+t.code)
            rhs=f'checked (by decide) validData {t.depth} {datum} (by decide +kernel)'
        else:
            a,b=part(t.left,acc),part(t.right,acc)
            rhs=f'safe_split validData {t.move} (by decide) {a} {b}'
        label=f'p{len(pieces)}_{len(acc)}'
        acc.append(options(f'theorem {label} : {sig} :=\n  {rhs}\n'))
        return label
    joints=[]
    def distribute(t):
        if t.bits<=limit:
            acc=[]
            ref=part(t,acc)
            module=f'Piece{name}_{len(pieces):03d}'
            save(module,[base],''.join(acc))
            pieces.append(module)
            return ref
        assert t.move>=0
        a,b=distribute(t.left),distribute(t.right)
        label=f'join{len(joints)}'
        sig=f'safe {n} sphereTable cfg {hex(t.w)}'
        joints.append(f'theorem {label} : {sig} :=\n  safe_split validData {t.move} (by decide) {a} {b}\n\n')
        return label
    last=distribute(root)
    joints.append(f'theorem excludes : ∀ x b : Fin {n} → ℕ, candidate cfg x b → False :=\n  safe_all validData (by decide +kernel) {last}\n\n#print axioms excludes\n')
    save('Excludes'+name,pieces,''.join(joints))
    Path(name+'.list').write_text('\n'.join([base]+pieces+['Excludes'+name])+'\n')
    print(name,root.bits,'bits',len(pieces),'parts',flush=True)
