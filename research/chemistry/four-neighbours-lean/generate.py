"""Recreate the numeric Lean proofs with Python 3.10+ and a C++20 compiler."""
from pathlib import Path
import hashlib, os, shutil, subprocess, tempfile
from generator import small, export, provedTable
here=Path(__file__).resolve().parent
def run():
    expected={}
    for line in (here/'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines():
        h,name=line.split()
        if Path(name).name!=name or not name.endswith('.lean'):
            raise ValueError(name)
        expected[name]=h
    full='FourNeighbours.lean' in expected
    dst=here/'sources'
    dst.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        old=Path.cwd()
        try:
            os.chdir(tmp)
            exe=Path(tmp)/'produce'
            subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O3',str(here/'gen.cpp'),'-o',str(exe)],check=True)
            subprocess.run([str(exe),'1','128',str(here/'grid67.txt'),'A'],check=True)
            small()
            if full:
                subprocess.run([str(exe),'2','128',str(here/'grid113.txt'),'B'],check=True)
                body='import Validate\nnamespace RingsCheck\n'+provedTable('B',4)+'\n#print axioms validData\nend RingsCheck\n'
                Path('TableB.lean').write_text(body,encoding='utf-8')
                for k in range(1,5):export('B',k,11000,700000)
            for name,wanted in sorted(expected.items()):
                path=Path(name)
                target=dst/name
                if not path.exists():path=target
                if hashlib.sha256(path.read_bytes()).hexdigest()!=wanted:
                    raise ValueError('Digest mismatch for '+name)
                if target.exists() and target.read_bytes()!=path.read_bytes():
                    raise ValueError('Refusing to overwrite local changes in '+name)
                if not target.exists():shutil.copyfile(path,target)
        finally:
            os.chdir(old)
    print('All',len(expected),'Lean source digests agree.')
if __name__=='__main__':run()
