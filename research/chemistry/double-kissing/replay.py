"""Rebuild all finite checks in the double kissing note from a clean directory."""
import argparse, hashlib, os, platform, re, resource, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

here=Path(__file__).resolve().parent
# Mesh, coarse words, retained boxes, SHA-256 of the text file written by single.cpp.
seeds={
  8:(4,1554,1471,'c5f913a8c84ddaac0a2c2a0e3669d954e22d4fc7336e2ac0e3ef0fff24012070'),
  9:(16,3934,2481,'31446c286ff052406ad51e8efa2e6788587824cd1a2ad2580ae9f9a1984ef2af'),
 10:(16,9034,1473,'90d57599dc7d6c0fae38af13c09ad9c61b8d106929afd39b602d4f0cd29c399c'),
 11:(4,16354,188,'8845b254f1571a96a98a9118c993def132c304bf0c90ddf6379e51b74236ca9c')}
# Oriented pairs, projected pairs, passed preliminary search, unresolved, nodes, lifts.
expected={11:(553096,553096,23485,0,145773,140938),
          10:(7309026,6330800,1516446,0,7794410,7590633)}

def require(cond):
    if not cond: raise ArithmeticError("replay mismatch")

def run(*args):
    subprocess.run([str(a) for a in args], cwd=work, check=True)

def capture(name,*args):
    path=work/(name+'.log')
    with path.open('w') as f:
        subprocess.run([str(a) for a in args], cwd=work, stdout=f, check=True)
    return path.read_text()

def make(name):
    run(os.environ.get('CXX','g++'),*flags,here/(name+'.cpp'),'-o',work/name)

def seed(n):
    h,coarse,size,digest=seeds[n]
    file=work/(str(n)+'.dat')
    text=capture('seed'+str(n),work/'single',n,h,2,'0 274 740 1162 1774',file)
    require(text.startswith(f'{n} step {h} coarse {coarse} remain {size} visits '))
    require(hashlib.sha256(file.read_bytes()).hexdigest()==digest)
    records=file.read_text().splitlines()
    require(len(records)==size and all(len(x.split())==2*n for x in records))
    print('Verified radial boxes',n,coarse,size,digest,flush=True)

def test(job):
    n,stride,offset=job
    a,b=seeds[n][2],seeds[19-n][2]
    text=capture(f'joint{n}-{offset}',work/'verify',n,4,work/(str(n)+'.dat'),
                 work/(str(19-n)+'.dat'),2,0,stride,offset)
    lines=text.splitlines()
    require(not any(x.startswith('open ') for x in lines))
    require(lines[-1]==f'completed 0 {a} of {a} rows stride {stride} offset {offset} unresolved 0')
    m=re.fullmatch(r'rows 0\.\.(\d+) count (\d+) projected (\d+) pass (\d+) open (\d+) nodes (\d+) lifts (\d+) peak \d+ time \S+',lines[-2])
    require(m is not None and int(m[1])==a-1)
    values=tuple(map(int,m.groups()[1:]))
    require(values[0]==len(range(offset,2*a*b,stride)) and values[3]==0)
    print('Verified',n,'stride',stride,'offset',offset,'oriented pairs',values[0],flush=True)
    return values

def replay():
    soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
    target=64*1024*1024
    if soft!=resource.RLIM_INFINITY and soft<target:
        resource.setrlimit(resource.RLIMIT_STACK,
            (target if hard==resource.RLIM_INFINITY else min(hard,target),hard))
    work.mkdir(parents=True,exist_ok=False)
    print('Replaying in',work,'jobs',args.jobs,'options',flags,flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(make, ['tables','twelve','controls']+
                      ([] if args.tests_only else ['single','verify'])))
        with (work/'table.txt').open('w') as out:
            subprocess.run([work/'tables'],stdout=out,cwd=work,check=True)
        run(sys.executable,here/'angles.py',work/'table.txt')
        run(work/'controls')
        run(work/'twelve')
        if args.tests_only:
            print('Control and table checks finished. Pair search skipped.')
            return
        list(pool.map(seed,[10,9,8,11]))
        for m in (11,10):
            jobs=[(m,args.jobs,k) for k in range(args.jobs)]
            data=list(pool.map(test,jobs))
            sums=tuple(map(sum,zip(*data)))
            require(sums==expected[m])
            print('Completed',m,19-m,'totals',*sums,flush=True)
        print('Verified both exclusions. All 7862122 oriented pairs resolved.',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--work',type=Path,default=Path('double-results'))
    parser.add_argument('--native',action='store_true')
    parser.add_argument('--tests-only',action='store_true')
    args=parser.parse_args()
    require(1<=args.jobs<=256)
    work=args.work.resolve()
    flags=['-std=c++20','-O3','-fwrapv']
    if args.native:
        flags.append('-march=native')
        if platform.machine() in ('x86_64','AMD64'):
            flags.append('-mprefer-vector-width=512')
    replay()
