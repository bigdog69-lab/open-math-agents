"""Compile and verify the stationary Lennard-Jones certificates from a clean directory."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import argparse, os, re, subprocess, sys
here=Path(__file__).resolve().parent
# Input, M, distance threshold, parameter U, Gram features, expected outer and inner counts.
cases=[
 ('new9.txt',9,Q(101,100),Q(1132,1000),65,(108,870984,15737876,202626,441458),
  'c31247781b3b48b6550799bcf6fa2c2d7b5936c5f82011db042594af4e0ac065'),
 ('boost12.txt',10,Q(401,400),Q(1036,1000),77,(108,1469204,31585212,269294,740568),
  'f3b21920c75d3a2287021e6fd7ca375a1bc829b505a46999f5a6deacc0cdddcc'),
 ('cross13.txt',11,Q(25041,25000),Q(102,100),148,(118,6129678,198476008,575956,3070805),
  '360da88cf87899027efe8d1c4ff2c8fbd414a056a31550b9fa1c0f3cfd39edfc')]

def require(test):
    if not test:raise ArithmeticError('certificate mismatch')

def inputs(row):
    name,m,r,u,d,counts,digest=row
    f=here/name
    require(sha256(f.read_bytes()).hexdigest()==digest)
    rows=f.read_text().splitlines()
    n,j,t,a,b,v=map(int,rows[0].split())
    require(n==m and j==11 and d==t and v==10**8 and Q(a,v)==(Q(45,100) if m==11 else Q(1,2)) and Q(b,v)==u)
    require(list(map(int,rows[1].split()))==[64,66,68,70,73,80,96,120,160,224,288])
    require(len(rows)==13+d and all(len(x.split())==8 for x in rows[2:13]))
    require(all(len(x.split())==43 for x in rows[13:]))
    require(r**6<2 and r**6/(2-r**6)<u<=Q(6,5))
    S=1<<39
    t=Q((2*S)//m-S//100000,S)
    require(Q(181,1000)<t<Q(2,m))
    lower=Q(a,v)
    maxd=Q(94,100) if m==11 else Q(935,1000)
    beta=Q(11,100) if m==11 else Q(12,100)
    require(maxd**6>2*lower/(1+lower))
    require(Q(m,16)+(m*m//4)*maxd/10<(1+lower)/(2*lower**2))
    require(Q(6,13)**6*Q(7,26)**7<Q(1,10**6))
    R=Q(9,2)
    require(2*u*(beta+1/(2*R))/R**6<Q(1,10000))
    require(u**2/(4*(1+u))<Q(164,1000))
    require(2*Q(1,10000)+(m-1)*beta*Q(164,1000)<t)
    print('Input',name,'verified, M',m,'distance',r,'U',u,'features',d,flush=True)

def make(name):
    subprocess.run([os.environ.get('CXX','g++'),*flags,here/(name+'.cpp'),'-o',work/name],check=True)

def case(row):
    name,m,r,u,d,counts,digest=row
    f=here/name
    test=subprocess.run([sys.executable,here/'rational.py',work/'control',f,'600'],
                        capture_output=True,text=True)
    if test.returncode:
        print(test.stdout,test.stderr,file=sys.stderr)
        test.check_returncode()
    require(test.stdout.startswith('600 exact comparisons,'))
    log=work/(f.stem+'.log')
    with log.open('w') as g:
        subprocess.run([work/'check',f],stdout=g,check=True)
    lines=log.read_text().splitlines()
    require(lines[0].startswith('tiles 116 n '+str(m+2)+' cap '))
    require(lines[1]=='tail nodes '+str(counts[0]))
    line=lines[-1]
    parsed=re.fullmatch(r'total 11932 nodes (\d+) z (\d+) sites (\d+) leaf (\d+) ms \d+',line)
    require(parsed is not None and tuple(map(int,parsed.groups()))==counts[1:])
    return [name+' '+test.stdout.strip(),lines[1],line.split(' ms ')[0]]

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,default=Path('stationary-results'))
    parser.add_argument('--jobs',type=int,choices=(1,2,3),default=1)
    parser.add_argument('--native',action='store_true')
    parser.add_argument('--sanitize',action='store_true')
    args=parser.parse_args()
    work=args.work.resolve()
    work.mkdir(exist_ok=False,parents=True)
    flags=['-std=c++20','-O3','-fno-sanitize-recover=all',
           '-fsanitize=undefined' if args.sanitize else '-fsanitize=signed-integer-overflow']
    if args.native:flags.append('-march=native')
    for row in cases:inputs(row)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(make,['control','check']))
        for lines in pool.map(case,cases):
            print(*lines,sep='\n',flush=True)
    print('Both uniform pair inequalities and all regression controls passed.')
