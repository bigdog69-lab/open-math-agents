"""Check upstream global comparisons or compare the entire local replay.

From this directory, with upstream ZIP in FILE, run
  python3 compare.py FILE global
  python3 compare.py FILE logs/stream.log [more .log files...]
  python3 compare.py FILE --baseline logs/baseline.log logs/stream.log [...]
The local reference file cases.tsv can also be checked with 'table'.
"""
from pathlib import Path
import re,sys,subprocess
from replay import cpp,core,work,tasks,z,prefix
if not __debug__:raise RuntimeError('assertions required')
def run_global():
    # Run the global numerical checks and both case-coverage tests in
    # the pinned verifier. Tree processing is separate, via replay.py.
    (work/'feup_core.hpp').write_bytes(core)
    start=cpp.index(b'    struct Job { int n0, n1, m;')
    assert start>cpp.index(b'max_n1 coverage bound failed!')
    (work/'check_global.cpp').write_bytes(cpp[:start]+b'    return std::fegetround() == FE_UPWARD ? 0 : 1;\n}\n')
    subprocess.run(['g++','-std=c++20','-O3','-frounding-math','-ffp-contract=off','check_global.cpp','-pthread','-o','check_global'],cwd=work,check=True)
    print(subprocess.check_output(['./check_global'],cwd=work).decode(),end='')
    print('Global and coverage tests passed.')
fields='id n0 n1 m leaves rt p inf emp splits'
def parsed(paths,full=True):
    rows={}
    for path in paths:
        pending=None
        for line in Path(path).read_text().splitlines():
            assert 'FAIL' not in line
            if line.startswith('start '):
                assert pending is None
                _,i,name,size=line.split()
                pending=int(i)
                assert tasks[pending][:2]==(int(size),name)
                assert pending not in rows
                counts=None
                splits=None
            if line.startswith('splits='):
                assert splits is None and pending is not None
                splits=int(line.split('=')[1])
            if line.startswith('SINGLE CASE'):
                match=re.fullmatch(r'SINGLE CASE \((\d+),(\d+),(\d+)\): PASS \(leaves=(\d+), rt=(\d+), p=(\d+), inf=(\d+), emp=(\d+)\)',line)
                assert counts is None and pending is not None
                counts=tuple(map(int,match.groups()))
                assert tasks[pending][2]==counts[:3]
            if line.startswith('end '):
                _,i,seconds=line.split()
                assert int(i)==pending and float(seconds)>=0 and counts is not None
                if full:assert splits is not None
                rows[pending]=counts+(splits,)
                pending=None
        assert pending is None
    return rows
def compare(rows):
    assert set(rows)==set(range(132))
    assert all(tasks[i][2]==row[:3] for i,row in rows.items())
    totals=tuple(sum(q) for q in zip(*(r[3:] for r in rows.values())))
    report=z.read(prefix+'replay_gcc15_rc4.log').decode()
    pattern=r'ALL 132 CASES VERIFIED .* leaves=(\d+) \(rt=(\d+), p=(\d+)\) infeas=(\d+) empty=(\d+) splits=(\d+)'
    assert tuple(map(int,re.search(pattern,report).groups()))==totals
    big=re.findall(r'BIG CASE \((\d+),(\d+),(\d+)\): PASS \(lv=(\d+), rt=(\d+), p=(\d+), inf=(\d+), emp=(\d+), sp=(\d+),',report)
    assert len(big)==7
    assert set(tuple(map(int,j)) for j in big)=={rows[i] for i,task in enumerate(tasks) if task[0]>=5000000}
    print('All 132 identifiers, the seven large-case records and all six totals agree.')
    print(dict(zip(fields.split()[4:],totals)))
def main():
    opt=sys.argv[2]
    if opt=='global':return run_global()
    table=Path(__file__).with_name('cases.tsv')
    lines=table.read_text().splitlines() if table.exists() else []
    if opt=='table':
        assert lines[0].split()==fields.split()
        assert len(lines)==133
        items=[tuple(map(int,s.split())) for s in lines[1:]]
        assert all(len(r)==10 and min(r)>=0 for r in items)
        return compare({r[0]:r[1:] for r in items})
    results=parsed(sys.argv[4 if opt=='--baseline' else 2:])
    compare(results)
    if opt=='--baseline':
        old=parsed([sys.argv[3]],False)
        assert set(old)==set(range(122))
        assert all(old[i][:-1]==results[i][:-1] for i in old)
        print('All 122 small-case counts match the unmodified verifier.')
    out='\t'.join(fields.split())+'\n'+''.join('\t'.join(map(str,(i,*results[i])))+'\n' for i in range(132))
    if lines:
        assert out==table.read_text()
        print('Complete match with cases.tsv.')
    else:
        Path('cases.tsv').write_text(out)
        print('Wrote cases.tsv.')
if __name__=='__main__':main()
