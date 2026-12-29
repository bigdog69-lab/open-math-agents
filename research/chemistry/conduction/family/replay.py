"""Compile the four conduction proofs from their sources in a clean directory.

Run with lake env python3 family/replay.py in a Lean 4.33.1 Mathlib environment.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
base = here.parent
modules = ['CixProof/Invertible', 'CixBlock', 'CixJoin', 'CixGraph',
           'CixTheorem', 'FamilyAudit']


def rebuild(folder):
    for name in ('modules.txt', 'axioms.txt', 'lean-toolchain', 'replay.py'):
        shutil.copyfile(base/'lean'/name, folder/name)
    for m in (folder/'modules.txt').read_text().split():
        if not m.replace('DCon/', '').isalnum() or '..' in m:
            raise ValueError('Invalid module name')
        f = m + '.lean'
        (folder/f).parent.mkdir(exist_ok=True)
        shutil.copyfile(base/'lean'/f, folder/f)
    subprocess.run([sys.executable, 'replay.py'], cwd=folder, check=True)
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    env['LEAN_PATH'] = os.pathsep.join([str(folder), env.get('LEAN_PATH', '')])
    for m in modules:
        f = m + '.lean'
        (folder/f).parent.mkdir(exist_ok=True)
        shutil.copyfile((base/'cix' if m.startswith('CixProof/') else here)/f, folder/f)
        cmd = ['lean', '-j1', '-DElab.async=false', '-DautoImplicit=false',
               '-o', m+'.olean', f]
        proc = subprocess.run(cmd, cwd=folder, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(m, flush=True)
        if proc.stdout:
            print(proc.stdout, end='', flush=True)
        want = (here/'axioms.txt').read_text() if m == 'FamilyAudit' else ''
        if proc.returncode or proc.stdout != want:
            raise SystemExit('Unexpected Lean diagnostics or axiom report.')
    print('Family and previous three exclusions verified.')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        rebuild(Path(tmp))
