"""Recheck both stand-alone Lean developments in a prepared Mathlib environment."""

import os
import subprocess
from pathlib import Path
from shutil import copyfile, which
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
lean = which("lean")
if not lean:
    raise SystemExit(
        "Run from a prepared Lake project with lake env python3 path/to/check_lean.py"
    )
version = subprocess.check_output([lean, "--version"], text=True)
print(version, end="")
if "version 4.33.1," not in version:
    raise SystemExit("Use Lean 4.33.1.")
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    copyfile(here / "lean-toolchain", work / "lean-toolchain")
    env = os.environ.copy()
    roots = [str(work)] + [
        str(Path(x).resolve()) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x
    ]
    env["LEAN_PATH"] = os.pathsep.join(roots)
    env["LEAN_NUM_THREADS"] = "1"
    for module in ["Dimer", "Audit", "Faces", "FaceAudit"]:
        source = module + ".lean"
        copyfile(here / source, work / source)
        result = subprocess.run(
            [
                lean,
                "-j1",
                "-DElab.async=false",
                "-DautoImplicit=false",
                "-o",
                module + ".olean",
                source,
            ],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
        )
        print(module, result.returncode, flush=True)
        print(result.stdout + result.stderr, end="")
        expected = (here / "axioms.txt").read_text() if module == "Audit" else ""
        if module == "FaceAudit":
            expected = (here / "faces-axioms.txt").read_text()
        if result.returncode or result.stderr or result.stdout != expected:
            raise SystemExit("Build failed or diagnostics differ from the reference.")
    print("Both developments and both axiom audits passed.")
