"""Replay Houlberg's v1.0.0 local certificate with bounded memory.

Pass the path to the exact verification ZIP as the first argument.
Generate a separate translation unit, reading the same records one by
one. Reuse the original interval functions on repeated binary arguments.
No numerical formula or certificate inequality is changed.
"""
from pathlib import Path
import hashlib, re, subprocess, sys, zipfile, time, os, shutil

if not __debug__:
    raise RuntimeError('assertions required')
archive=Path(sys.argv[1])
work=Path('local-replay')
work.mkdir(exist_ok=True)
def sha(b):
    return hashlib.sha256(b).hexdigest()
assert sha(archive.read_bytes())=='94ddae3c6b4fc061e62e99901788ffd09920fe3975b6817b72b82f970457d08a'
z=zipfile.ZipFile(archive)
prefix='cert_v1/'
hashes={n:h for h,n in (line.split() for line in z.read(prefix+'SHA256SUMS').decode().splitlines())}
def item(n):
    b=z.read(prefix+n)
    assert sha(b)==hashes[n]
    return b
cpp=item('verify_cpp_feup.cpp')
core=item('feup_core.hpp')
assert sha(cpp)=='f4762085d3b2f541c5e9f4d277127a08176c8f47e6f5dd576bf01209e3069f97'
assert sha(core)=='ce22c55d8f2872f6fe32db9835c83d9b5d15fbf8f4ba0318b6b11df46cf2c9d5'
tasks=[]
for n0 in range(6):
    for n1 in range(8-n0):
        for m in range(4):
            name=f'nodes/case_{n0}_{n1}_{m}.json'
            tasks.append((z.getinfo(prefix+name).file_size,name,(n0,n1,m)))
assert len(tasks)==132
tasks.sort()
def prepare():
    (work/'feup_core.hpp').write_bytes(core)
    (work/'baseline.cpp').write_bytes(cpp)
    code=cpp.decode()
    anchor='static Iv phi_smooth_pt'
    cache=Path(__file__).with_name('reuse.hpp').read_text()
    names=['F_disk_iv','sigma_sphere_iv','H_lower_point_iv','dF_dd_iv','dF_ds_iv','dA_dd_iv','dA_ds_iv','M_in1_box_iv','M_in2_box_iv','M_out_box_iv']
    for tag,func in enumerate(names,1):
        cache+=f'#define {func}(...) saved<{tag}>([&]{{return feup::{func}(__VA_ARGS__);}},__VA_ARGS__)\n'
    code=code.replace(anchor,cache+'\n'+anchor,1)
    a=code.index('    JVal root;')
    b=code.index('    if (root.kind',a)
    code=code[:a]+r'''    const std::string marker = "\"nodes\":[";
    auto initial = content.find(marker);
    if (initial == std::string::npos) return false;
    initial += marker.size();
    std::string header=content.substr(0,initial)+"]}";
    JParser hp{header,0};
    JVal root=hp.parse();
    if(hp.i!=header.size()) return false;
    JParser stream{content,initial};
'''+code[b:]
    code=code.replace('    const auto& recs = root.ov["nodes"].av;', '    if (leaf_threads != 1) return false;')
    a=code.index('        if (pos >= recs.size())')
    b=code.index('        if (rec.kind',a)
    code=code[:a]+r'''        stream.ws();
        if(pos && (stream.i>=content.size() || content[stream.i++]!=',')) return false;
        JVal rec=stream.parse();
        ++pos;
        if(pos%20000==0) {
            std::fprintf(stderr,"nodes %zu leaves %d time %.2f\n",pos,leaves,(double)clock()/CLOCKS_PER_SEC);
            std::fflush(stderr);
        }
'''+code[b:]
    code=code.replace('    return pos == recs.size();',r'''    for(char c:std::string("]}")) {
        stream.ws();
        if(stream.i>=content.size() || content[stream.i++]!=c) return false;
    }
    stream.ws();
    std::printf("splits=%d\n",splits);
    return stream.i==content.size();''')
    assert 'recs' not in code and 'leaf_threads != 1' in code
    (work/'stream.cpp').write_text(code)
    for src in ['stream','baseline']:
        subprocess.run(['g++','-std=c++20','-O3','-frounding-math','-ffp-contract=off',src+'.cpp','-pthread','-o',src],cwd=work,check=True)
        symbols=subprocess.check_output(['nm','-u',src],cwd=work).decode()
        assert not re.search(r'\b(acos|asin|atan)(f|l)?@',symbols)
        assembly=subprocess.check_output(['objdump','-d',src],cwd=work).decode()
        assert not re.search(r'\bv?fn?m(add|sub)',assembly,re.I)
    print('Built stream and baseline, no fused multiply-add or external inverse trig instructions.')
def main():
    which=sys.argv[2] if len(sys.argv)>2 else 'prepare'
    if which=='prepare':
        prepare()
        print('ZIP and source identities verified.')
        return
    assert which in ('baseline','stream')
    start,stop=(int(x) for x in sys.argv[3:5])
    assert 0<=start<stop<=132
    for idx in range(start,stop):
        size,name,ids=tasks[idx]
        before=time.monotonic()
        print('start',idx,name,size,flush=True)
        if which=='baseline':assert size<5000000
        p=subprocess.Popen(['./'+which,'/dev/stdin',*map(str,ids)],cwd=work,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        check=hashlib.sha256()
        with z.open(prefix+name) as r:
            while b:=r.read(1<<18):
                check.update(b)
                p.stdin.write(b)
        p.stdin.close()
        assert check.hexdigest()==hashes[name]
        answer=p.stdout.read().decode().strip()
        print(answer,flush=True)
        assert p.wait()==0 and 'PASS' in answer and 'FAIL' not in answer
        print('end',idx,round(time.monotonic()-before,3),flush=True)

if __name__=='__main__':
    main()
