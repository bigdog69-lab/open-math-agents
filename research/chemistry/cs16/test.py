"""Negative tests on the published 29-box certificate. Run with python3 test.py.

An optional argument names the compiled GMP verifier. It gets the same damaged
numerical rows as the Python flight tests as well as truncated and extra rows.
"""
import copy
import io
import json
import subprocess
import sys
import tempfile
from contextlib import redirect_stdout
from pathlib import Path
import verify

if len(sys.argv) > 2:
    raise SystemExit("Usage: python3 test.py [./majorant]")
exe = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else None
source = Path(__file__).with_name("answer.json")
doc = json.loads(source.read_text())


def table(data):
    rows = [[len(data["boxes"])]]
    for b in data["boxes"]:
        rows.append(b["center"] + b["exit"] + b["entry"][:1] + [b["time"]])
    return "".join(" ".join(map(str, row)) + "\n" for row in rows)


def reject_cpp(msg, numbers):
    run = subprocess.run([exe], input=numbers, capture_output=True, text=True)
    assert run.returncode == 1 and "certificate rejected" in run.stderr, msg
    print("GMP rejected", msg)


def reject(msg, change, numeric=False, edge=None):
    tmp = copy.deepcopy(doc)
    change(tmp)
    path.write_text(json.dumps(tmp))
    try:
        with redirect_stdout(io.StringIO()):
            verify.verify(path)
    except AssertionError as exc:
        if edge is not None:
            assert exc.args == (edge,), (msg, exc.args)
        print("Python rejected", msg)
    else:
        raise AssertionError(msg)
    if numeric and exe:
        reject_cpp(msg, table(tmp))


def swap(d):
    # Preserve all section, disjointness, time and graph constraints.
    b = d["boxes"]
    b[2], b[28] = b[28], b[2]


with tempfile.TemporaryDirectory() as folder:
    path = Path(folder)/"modified.json"
    assert len(verify.read(source)[0]) == 29
    reject("wrong system", lambda d: d.update(system="CS9"))
    reject("wrong direction", lambda d: d["section"].update(direction=1))
    reject("missing loop", lambda d: d["transition"][0].__setitem__(0, 0))
    reject("missing common scale", lambda d: d.update(denominator=0))
    reject("inexact input", lambda d: d["boxes"][0].update(time=12.5e18))
    reject("overlap", lambda d: d["boxes"].__setitem__(1, d["boxes"][0]), True)
    reject("wrong time", lambda d: d["boxes"][0].update(time=9*10**18), True)
    reject("misassigned target", swap, True, (0, 28))
    if exe:
        reject_cpp("missing data", table(doc).split("\n", 2)[0]+"\n")
        reject_cpp("unexpected data", table(doc)+"0\n")
    bad = subprocess.run([sys.executable, "-O", str(source.with_name("verify.py"))],
                         capture_output=True, text=True)
    assert bad.returncode != 0 and "assertions enabled" in bad.stderr
    print("Python refused to run with assertions disabled.")
print("Rejection tests passed.")
