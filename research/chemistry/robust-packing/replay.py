"""Check local packing estimates for bonds from 1 to 1.001. Use a new work directory."""
import argparse, hashlib, os, platform, re, resource, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

here=Path(__file__).resolve().parent
# n: dihedral words, coarse words, projected boxes, sum of widths, SHA-256 of boxes.
seeds={
  8:(4435,2814,1852,1517359,'583bf33e36e90ef9e97c209aceaff818e0e0666b193b9658ac6d700d132fafa2'),
  9:(15084,7423,2816,2280994,'9bb3fa8851518d3da9727192292cc91163834efc1078b3858281146378a9a139'),
 10:(53764,17839,1483,1037188,'2b25c54caf509879095bd6b0b4c99bca9fcca2fe96a039193edb1a2e1a22e1dc'),
 11:(192700,35535,196,54205,'fc67bca40b203d8bb519faf0c0b21868cc47d7eab888d92035efbeb10bcf64f0'),
 12:(704370,55462,0,0,'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855')}
expected={11:(725984,55405,384258,1063), 10:(8352256,2246039,13822983,644)}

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
    w,coarse,size,c,digest=seeds[n]
    file=work/(str(n)+'.txt')
    text=capture('side'+str(n),work/'sides','grid',work,1,n)
    require(text.startswith(f'size {n} bracelets {w} coarse {coarse} kept {size} cells {c} elapsed '))
    require(hashlib.sha256(file.read_bytes()).hexdigest()==digest)
    records=file.read_text().splitlines()
    require(len(records)==size and all(len(x.split())==2*n+n*n for x in records))
    print('Verified one side',n,w,coarse,size,digest,flush=True)

def test(job):
    n,stride,offset=job
    a,b=seeds[n][2],seeds[19-n][2]
    text=capture(f'pair{n}-{offset}',work/'pair','grid',work,n,stride,offset)
    lines=text.splitlines()
    require(not any(x.startswith('open ') for x in lines))
    require(lines[-1]==f'done {a} {b} unresolved 0')
    m=re.fullmatch(fr'side {n} from 0 through {a-1} stride {stride} offset {offset} count (\d+) angular (\d+) nodes (\d+) worst (\d+) unresolved 0 seconds \S+',lines[-2])
    require(m is not None)
    values=tuple(map(int,m.groups()))
    require(values[0]==len(range(offset,2*a*b,stride)))
    print('Verified',n,'stride',stride,'offset',offset,'oriented pairs',values[0],flush=True)
    return values

tables={
    'ordinary': 'b79f0d2f3085b95c6983611073e523ecefdc2bca4ab79e31ab7c9e9788bafcdb',
    'special': 'b9367e3c1f59338eef45c19b815d11a6e2d4aef5d9be4c99b0959f18525725f2',
    'cosines': '104568e6148662401eaa1fb1fa7dc0a3518f6b5a93d544156cf3ded661c8382e',
    'case3': '32d72b611b97bd8d53d4f06e51cb820f9da2da320386a086d0ed2e0679f60148',
    'case6': 'a13e877646518de851423424ae4f86eb264017c391b5d30d9abb296fb925674a',
    'case9': 'f7e665db1a3d9f078689edac148ec8a776558ab7366169d483c30859d8aafa28',
}
anglesOutput="""test 3 words 333990 coarse 59704 kept 255 widths 98030
test 6 words 651240 coarse 92145 kept 130 widths 39763
test 9 words 492160 coarse 53962 kept 178 widths 55215
"""
refineOutput="""masks 3 boxes 255 assignments 1461 nodes 3071 peak 75
masks 6 boxes 130 assignments 6776 nodes 8602 peak 73
masks 9 boxes 178 assignments 17436 nodes 79796 peak 1803
"""
ringsOutput="""rings words 1032192 coarse 10158 kept 1608 assignments 16080 nodes 16080 peak 1
"""

def validate(*names):
    for name in names:
        require(hashlib.sha256((work/name).read_bytes()).hexdigest()==tables[name])

def neighbourhoods():
    require(capture('angles',work/'directions','shell')==anglesOutput)
    validate('case3','case6','case9')
    print(anglesOutput.strip(),flush=True)
    require(capture('refine',work/'refine')==refineOutput)
    print(refineOutput.strip(),flush=True)
    require(capture('rings',work/'rings')==ringsOutput)
    print(ringsOutput.strip(),flush=True)

def uniqueness():
    text=capture('partner',work/'directions','pair')
    require(text=='partners 2099200 coarse 509851 remain 0\n')
    print(text.strip(),flush=True)

def local_checks(pool):
    list(pool.map(make,['directions','refine','examples','rings']))
    run(sys.executable,here/'parameters.py')
    validate('ordinary','special','cosines')
    run(work/'examples')
    first=pool.submit(neighbourhoods)
    second=pool.submit(uniqueness)
    first.result()
    second.result()
    print('All local direction and missing bond checks passed.',flush=True)

def replay():
    soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
    target=64*1024*1024
    if soft!=resource.RLIM_INFINITY and soft<target:
        resource.setrlimit(resource.RLIMIT_STACK,
            (target if hard==resource.RLIM_INFINITY else min(hard,target),hard))
    work.mkdir(parents=True,exist_ok=False)
    print('Replaying in',work,'jobs',args.jobs,'options',flags,flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        if not (args.double_only or args.tests_only):
            local_checks(pool)
        if args.local_only:
            return
        list(pool.map(make, ['sides','pair','controls']))
        run(sys.executable,here/'grid.py','grid',1776,1001,1000,4)
        require(hashlib.sha256((work/'grid').read_bytes()).hexdigest()==
                '18ba15cb91781308fe71b816828343a2a97542240d97b37ba8f75eceac51d9bb')
        run(work/'controls','grid')
        list(pool.map(seed,[12,10,9,8,11]))
        if args.tests_only:
            print('Control and one-side checks finished. Pair search skipped.')
            return
        for m in (11,10):
            jobs=[(m,args.jobs,k) for k in range(args.jobs)]
            data=list(pool.map(test,jobs))
            totals=tuple([sum(v[j] for v in data) for j in range(3)]+[max(v[3] for v in data)])
            print('Completed',m,19-m,'totals',*totals,flush=True)
            require(totals[0]==2*seeds[m][2]*seeds[19-m][2])
            require(totals==expected[m])
        print('Verified both exclusions.',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--work',type=Path,default=Path('results'))
    parser.add_argument('--native',action='store_true')
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument('--tests-only',action='store_true',help='Joint controls and one-side covers only')
    modes.add_argument('--local-only',action='store_true',help='Additional single-centre results only')
    modes.add_argument('--double-only',action='store_true',help='Double kissing, including controls and covers')
    parser.add_argument('--sanitize',action='store_true')
    args=parser.parse_args()
    require(1<=args.jobs<=256)
    work=args.work.resolve()
    flags=['-std=c++20','-O3']
    if args.sanitize:
        flags+=['-fsanitize=undefined','-fno-sanitize-recover=all']
    else:
        flags.append('-fwrapv')
    if args.native:
        flags.append('-march=native')
        if platform.machine() in ('x86_64','AMD64'):
            flags.append('-mprefer-vector-width=512')
    replay()
