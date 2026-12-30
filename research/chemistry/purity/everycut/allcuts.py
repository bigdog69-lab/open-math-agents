"""Replay all individual certificates for the finite purity theorem.

Python 3.10+ is required. Add python-flint for the second verification.
Run from this directory or anywhere else without disabling assertions.
"""
from pathlib import Path
from collections import Counter
import gzip
import hashlib
import importlib.util
import json
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Enable assertions")
here = Path(__file__).resolve().parent
maximum = 100

def load(path):
    info = importlib.util.spec_from_file_location('certificate', path)
    module = importlib.util.module_from_spec(info)
    info.loader.exec_module(module)
    return module

def read(path):
    print(hashlib.sha256(path.read_bytes()).hexdigest(), path.name, flush=True)
    with gzip.open(path,'rt',encoding='ascii') as f:
        return json.load(f)

def run(second):
    # As in the manuscript, count each cut only at its smaller side.
    method = 'independent' if second else 'verify'
    gram = load(here / (method + '.py'))
    mat = load(here.parent / 'unequal' / ('polynomial.py' if second else 'verify.py'))
    points = read(here / 'points.json.gz')
    records = {}
    for f in sorted((here / 'gram').glob('*.json.gz')):
        for item in read(f):
            i = item['n'],item['k']
            assert i not in records
            records[i] = item
    count = Counter()
    with TemporaryDirectory() as tmp:
        for n in range(2, maximum+1):
            for k in range(1, n//2+1):
                a = n-k
                if k==1:
                    count['Pauli'] += 1
                elif a<=k+1:
                    # Use the theorem in ../cross, including its odd transfer.
                    assert n<=201
                    count['middle'] += 1
                elif 14<=k<=25:
                    # Use the result in ../unequal, including its point cases.
                    count['all complementary sizes'] += 1
                elif (n,k) in records:
                    rec = records.pop((n,k))
                    if second:
                        assert gram.check(rec)==(n,k)
                    else:
                        result = gram.verify(rec)
                        assert result[:2]==(n,k)
                        print("GRAM",n,k,"entries",result[2],"margin ratio",result[-1],flush=True)
                    count['individual Gram'] += 1
                else:
                    name = f'point-{k}-{a}'
                    data = points.pop(name)
                    p = Path(tmp)/(name+'.json')
                    p.write_text(json.dumps(data))
                    if second:
                        assert all(type(row) is list and len(row)==1 for row in data)
                        assert len(data)==1+k*(k-1)//2
                        v = mat.inspect(p,1000)
                        print("FLINT",k,a,"positive",v,flush=True)
                    else:
                        mat.verify(k,a,p,1000,True)
                    p.unlink()
                    count['individual matrix'] += 1
            print("COVERED",n,n//2,"cuts",flush=True)
    assert not records and not points
    assert sum(count.values())==maximum**2//4
    print("PASS",maximum,sum(count.values()),dict(count),flush=True)

if __name__=='__main__':
    if len(sys.argv)!=2 or sys.argv[1] not in ['standard','flint']:
        sys.exit("Supply either standard or flint.")
    run(sys.argv[1]=='flint')
