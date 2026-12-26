"""Rebuild the proof in order and compare the three axiom reports.

Use Lean 4.33.1 in a built Mathlib environment. The LEAN_PATH inherited
from "lake env" supplies the Mathlib modules.
"""
from pathlib import Path
import os, re, subprocess, time, sys

root = Path(__file__).resolve().parent
os.chdir(root)
dep = root.parent/'lean'
subprocess.run([sys.executable, str(dep/'replay.py')], check=True)
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join([str(root), str(dep), env.get('LEAN_PATH', '')])
env['LEAN_NUM_THREADS'] = '1'
version = subprocess.check_output(['lean', '--version'], text=True, env=env)
print(version.strip(), flush=True)
if 'version 4.33.1,' not in version:
    raise SystemExit('Use Lean 4.33.1.')
names = (root/'modules.txt').read_text().split()
start = time.monotonic()
for i, name in enumerate(names, 1):
    if not re.fullmatch(r'(?:CixProof/)?[A-Za-z0-9]+', name):
        raise SystemExit('Unexpected module name.')
    r = subprocess.run(['lean', '-j1', '-DElab.async=false', '-DautoImplicit=false',
                        '-o', name+'.olean', name+'.lean'],
                       env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(f'{i:2d}/{len(names)} {name}   {time.monotonic()-start:.1f} s', flush=True)
    if r.stdout:
        print(r.stdout, end='', flush=True)
    if r.stdout and name != 'CixAudit':
        raise SystemExit('Unexpected diagnostics.')
    if r.returncode:
        sys.exit(r.returncode)
    if name == 'CixAudit' and r.stdout != Path('axioms.txt').read_text():
        raise SystemExit('The axiom report differs from the expected text.')
print('Rebuild and axiom comparison passed.', flush=True)
