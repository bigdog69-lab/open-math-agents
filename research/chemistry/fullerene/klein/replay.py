"""Rebuild from source in a clean directory. Pass the planar-code directory
as the optional argument to also regenerate the tables and the certificates.
"""
import hashlib, os, shutil, subprocess, sys, tempfile
from pathlib import Path

if not __debug__:
    raise SystemExit('Enable assertions.')
here=Path(__file__).resolve().parent
for line in (here/'SHA256SUMS.txt').read_text().splitlines():
    digest,path=line.split()
    assert hashlib.sha256((here/path).read_bytes()).hexdigest()==digest,path

with tempfile.TemporaryDirectory() as t:
    tmp=Path(t)
    shutil.copyfile(here/"lean-toolchain",tmp/"lean-toolchain")
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([t]+[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p])
    def run(argv):
        return subprocess.run(argv,cwd=t,env=env,check=True,stdout=subprocess.PIPE).stdout
    for name in ['KleinFour','Isolated','RotationTables','OtherCages','VerifyAll']:
        f=name+'.lean'
        shutil.copyfile(here/f,tmp/f)
        out=run(['lean','-o',name+'.olean',f])
        if name=='VerifyAll':
            assert out==(here/'axioms.txt').read_bytes()
            assert out.count(b'[propext, Classical.choice, Quot.sound]')==12
            assert out.count(b"[propext, Quot.sound]")==1 and len(out.splitlines())==13
        else:
            assert out==b'',out.decode()
        print('checked',name,flush=True)
    assert run([sys.executable,str(here/'decomp.py')])==(here/'decomp.txt').read_bytes()
    print('checked all 10395 pairings',flush=True)
    if len(sys.argv)>1:
        root=str(Path(sys.argv[1]).resolve())
        for prog,report,source in [('cages','cages.txt',''),('tables','labels.tsv','RotationTables.lean'),('exceptional','oddsets.txt','OtherCages.lean')]:
            argv=[sys.executable,str(here/(prog+'.py')),root]
            if source:argv.append('new.lean')
            output=run(argv)
            assert output==(here/report).read_bytes(),report
            (tmp/report).write_bytes(output)
            if source:assert (tmp/'new.lean').read_bytes()==(here/source).read_bytes(),source
            print('reproduced',report,flush=True)
        print('checked all 173 distance tables',flush=True)
