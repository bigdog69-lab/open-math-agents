"""Compile the proof modules in dependency order, checking each source digest first.

Run under lake env from a Lean 4.33.1 project with the Mathlib revision in README.md.
This script builds only local .olean files and does not install anything.
"""
from pathlib import Path
import argparse, hashlib, os, re, subprocess, time
from concurrent.futures import ThreadPoolExecutor
here = Path(__file__).resolve().parent
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def build(name):
    src = root / (name + '.lean')
    if sha(src) != sources[src.name]:
        raise SystemExit('Digest mismatch for '+src.name)
    obj = root / (name + '.olean')
    start = time.monotonic()
    proc = subprocess.run([lean, '-j1', '-DElab.async=false', '-o', obj.name, src.name],
                          env=env, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = proc.stdout.decode('utf-8',errors='replace')
    if proc.returncode:
        print(text[:2400],flush=True)
        raise RuntimeError('Lean failed in '+name)
    if '#print axioms' in src.read_text(encoding='utf-8'):
        found = re.findall(r"depends on axioms:\s*\[([^\]]*)\]",text)
        if not found or any(set(s.replace(' ', '').replace('\n','').split(',')) !=
                            {'propext','Classical.choice','Quot.sound'} for s in found):
            raise RuntimeError('Check the reported axioms in '+name+'\n'+text[:700])
    if text.strip():
        print(text.strip(),flush=True)
    print(name, 'checked in', round(time.monotonic()-start,1), 'seconds', flush=True)
def wave(names):
    with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        list(pool.map(build,names))
if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--source',type=Path,default=here/'sources')
    p.add_argument('--count-only',action='store_true')
    opts=p.parse_args()
    if opts.jobs<1: p.error('choose a positive job count')
    root=opts.source.resolve()
    sources={}
    for line in (here/'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines():
        dig,f=line.split()
        if not re.fullmatch('[A-Za-z0-9_]+[.]lean',f):raise ValueError(f)
        sources[f]=dig
    lean=os.environ.get('LEAN','lean')
    version=subprocess.check_output([lean,'--version'],text=True)
    print(version.strip(),flush=True)
    if 'version 4.33.1,' not in version:raise SystemExit('Use Lean 4.33.1 for this replay.')
    env=dict(os.environ)
    paths=[str(root)]+[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    env['LEAN_PATH']=os.pathsep.join(paths)
    env['LEAN_NUM_THREADS']='1'
    # Verify every input before rebuilding any local module.
    for name in sources:
        path=root / name
        if not path.is_file() or sha(path)!=sources[name]:raise SystemExit('Missing or changed source file '+name)
    # All dependencies are compiled in order, even on a rerun.
    for name in ['BitGrid','Spec','Validate','Cycle','Revisit','Split','Rank','Tree','GeometricReduction','Counting','TableSmall']:
        build(name)
    wave(['Small'+str(i) for i in range(1,5)])
    build('ContactCount')
    if not opts.count_only and 'FourNeighbours.lean' in sources:
        build('Covering')
        build('TableB')
        for i in range(1,5):
            build('RootB'+str(i))
        wave(sorted(x[:-5] for x in sources if x.startswith('PieceB')))
        wave(['ExcludesB'+str(i) for i in range(1,5)])
        build('CoverAnnulus')
        build('FourNeighbours')
