"""Test that both angular checkers reject costly or insufficient witnesses."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
header, *rows = (here / "rings.txt").read_text().splitlines()
tests = [
    ("over budget", [header]+2*rows, ("budget", "budget")),
    ("missing rings", [header, rows[-1]], ("unresolved ", "Undecided at ")),
]
with TemporaryDirectory() as work:
    folder = Path(work)
    for file in ("verify.py", "cover.cpp", "independent.py", "independent.cpp"):
        shutil.copy(here/file,folder/file)
    for name, lines, messages in tests:
        (folder/"rings.txt").write_text("\n".join(lines)+"\n")
        for program, message in zip(("verify.py","independent.py"),messages):
            run = subprocess.run([sys.executable, "-B", program], text=True,
                                 cwd=folder, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            if not run.returncode or message not in run.stdout:
                raise RuntimeError((program, name, run.stdout))
            print(program, "rejected", name, flush=True)
