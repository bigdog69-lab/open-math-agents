#!/usr/bin/env python3
"""Rebuild the five-center comparison in the pinned Mathlib environment."""
from pathlib import Path
import os, re, hashlib, subprocess, sys, time
root = Path(__file__).resolve().parent
sources = (root / 'modules.txt').read_text().splitlines()
out = root / 'build'
lean = os.environ.get("BENZENOID_LEAN", "lean")

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def check():
    if sys.argv[1:] not in ([], ['--resume']):
        raise SystemExit('python3 replay.py [--resume]')
    if not __debug__:
        raise SystemExit('Please use normal Python without -O')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    print(version, flush=True)
    assert 'version 4.33.1,' in version, 'Use the Lean version in lean-toolchain'
    assert len(sources) == len(set(sources)) == 52 and sources[-1] == 'Comparison.lean'
    assert all(re.fullmatch(r'(?:OMA(?:Statements|Reductions)/)?[A-Za-z0-9_]+\.lean', n) for n in sources)
    out.mkdir(exist_ok=True)
    env = os.environ.copy()
    # Keep the caller's Mathlib paths absolute when changing directory.
    paths = [str(out)] + [str(Path(p).resolve()) for p in env.get('LEAN_PATH', '').split(os.pathsep) if p]
    env['LEAN_PATH'] = os.pathsep.join(paths)
    env['LEAN_NUM_THREADS'] = '1'
    state = hashlib.sha256(version.encode())
    for i, f in enumerate(sources, start=1):
        source = root / f
        obj = (out / f).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        ok = obj.with_suffix('.checked')
        log = obj.with_suffix('.log')
        state.update((f + ' ' + digest(source) + '\n').encode())
        stamp = state.hexdigest()
        if (sys.argv[1:] and obj.is_file() and ok.is_file() and log.is_file()
                and ok.read_text().strip() == stamp + ' ' + digest(obj) + ' ' + digest(log)):
            print(i, 'resumed', f, flush=True)
            continue
        if ok.exists():
            ok.unlink()
        print(i, 'checking', f, flush=True)
        begin = time.monotonic()
        with log.open('wb') as stream:
            status = subprocess.call([lean, '-j1', '-DElab.async=false', '-DautoImplicit=false',
                                      '-o', str(obj), f],
                                     cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
        if status or not obj.is_file() or 'sorryAx' in log.read_text():
            print(log.read_text()[-2000:])
            raise SystemExit('Check stopped at ' + f)
        print('OK', f, '%.1f s' % (time.monotonic() - begin), flush=True)
        ok.write_text(stamp + ' ' + digest(obj) + ' ' + digest(log) + '\n')
    report = (out / 'Comparison.log').read_text()
    for name in ['energy_of_small', 'four', 'no_arm', 'weighted', 'energy']:
        line = "'FiveCenter.%s' depends on axioms: [propext, Classical.choice, Quot.sound]" % name
        assert line in report.splitlines(), name
        print(line)
    print('Verified the five-center comparison in 52 modules.')

if __name__ == '__main__':
    check()
