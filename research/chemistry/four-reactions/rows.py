"""Read the numbered Hopf list from the published supplement, or use rows.tsv.
Fetch only on request. The authors' PDF remains at its original source.
"""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
from collections import Counter
import re, subprocess, sys, tempfile

here=Path(__file__).resolve().parent
ref="1c2b8eac379368be77835a261785c57bd91f51c9"
url="https://raw.githubusercontent.com/balazsboros/reaction_networks/"+ref+"/quadratic_2_4_2/quadratic_2_4_2.pdf"
digest="db39b17a68097c6b8691db797b7496d7d393bc82b801b9e90701b3e5e0260558"

def extract(raw):
    if sha256(raw).hexdigest()!=digest:
        raise ValueError("Check the source PDF hash.")
    with tempfile.TemporaryDirectory() as t:
        p=Path(t)/"list.pdf"
        p.write_bytes(raw)
        lines=subprocess.check_output(["pdftotext","-layout",str(p),"-"]).decode().splitlines()
    result={}
    for line in lines:
        m=re.match(r"\s*\((\d+)\)\s*(2X\s*⟶.*)",line)
        if not m or int(m[1])!=len(result)+1: continue
        u=m[2].split()
        assert len(u)>=12 and all(u[j]=="⟶" for j in (1,4,7,10))
        result[int(m[1])]=tuple(u[j]+">"+u[j+2]for j in (0,3,6,9))
    assert len(result)==198
    return result

def complex_pair(s):
    a=b=0
    if s!="0":
        for part in s.split("+"):
            assert part[-1] in "XY"
            n=int(part[:-1]or 1)
            if part[-1]=="X":a+=n
            else:b+=n
    return a,b

def row_group(row):
    steps=[tuple(complex_pair(u)for u in r.split(">"))for r in row]
    assert len(steps)==4 and all(sum(s)<=2 and sum(t)<=3 and s!=t for s,t in steps)
    if any(not any(s[j]==0 and t[j]>0 for s,t in steps)for j in (0,1)):
        return "axis"
    start,mixed,third,last=row
    assert start=="2X>3X"
    if mixed in ("X+Y>0","X+Y>Y") and third in ("X>Y","X>2Y","X>3Y","X>X+Y","X>2X+Y") and last in ("Y>X","Y>2X","Y>3X"):
        assert mixed=="X+Y>Y" or third!="X>2X+Y"
        return "A"
    if third in ("2X>Y","2X>2Y","2X>3Y","2X>X+2Y","2X>2X+Y"):
        if mixed=="X+Y>0" and last in ("0>X","0>2X+Y"):
            return "B"
        if mixed=="X+Y>0" and last in ("Y>X","Y>2X","Y>3X","Y>X+Y"):
            return "C"
        if mixed=="X+Y>Y" and last in ("Y>X","Y>2X","Y>3X"):
            return "D"
    if mixed in ("X+Y>2X","X+Y>3X") and third=="X>0" and last in ("0>X+Y","0>2X+Y","0>X+2Y"):
        a,b=steps[-1][1]
        u=steps[1][1][0]-1
        return "E" if u*b<=2*a else "known"
    if mixed=="X+Y>X" and third in ("X>Y","X>2Y","X>3Y") and last=="Y>X+2Y":
        return "F"
    if mixed in ("X+Y>2Y","X+Y>3Y") and last in ("0>2X+Y","0>X+Y","0>X+2Y"):
        if third=="2Y>0":return "G"
        if third=="Y>0":return "I"
    if mixed=="X+Y>Y" and third=="X>2X+Y" and last in ("2Y>X","2Y>2X","2Y>3X","2Y>2X+Y"):
        return "H"
    raise ValueError(row)

def load():
    allrows={}
    for line in (here/"rows.tsv").read_text().splitlines()[1:]:
        i,*line=line.split("\t")
        allrows[int(i)]=tuple(line)
    assert set(allrows)==set(range(1,199))
    return allrows

def classify(table):
    counts=Counter()
    for n,r in table.items():
        w=row_group(r)
        counts[w]+=1
        if w=="known":assert n==171
    for w in sorted(counts):print(w,counts[w])
    return counts

if __name__=="__main__":
    if not __debug__:raise SystemExit("Enable assertions.")
    table=load()
    if len(sys.argv)>1:
        if sys.argv[1]=="fetch":
            with urlopen(url,timeout=50) as response:raw=response.read()
        else:raw=Path(sys.argv[1]).read_bytes()
        assert extract(raw)==table
        print("All rows match the pinned PDF.")
    c=classify(table)
    assert c==dict(axis=106,A=22,B=10,C=20,D=15,E=5,F=3,G=6,H=4,I=6,known=1)
