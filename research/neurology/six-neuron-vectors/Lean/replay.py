"""Replay in an empty module directory, with Mathlib on LEAN_PATH."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
import argparse
import csv
import os
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
MODULES = """PolyCheck PolyGeometry Examples DataA1 DataA2 DataA3 DataB1 DataB2
Attained ClosedCode LowerBase Sunflower HullTrace BasicCases PetalCases
TwoUnions UnionCase Rim RimCases Dimensions Audit""".split()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def norm(s):
    return re.sub(r"\s+", "", s)


def check_inputs(sources):
    with (ROOT / "dimensions.csv").open(encoding="utf-8", newline="") as f:
        data = list(csv.DictReader(f))
    tags = [s + str(i) for s in ("A1", "A2", "A3", "B1", "B2") for i in range(1, 11)]
    require([re.sub(r"[. ()]", "", row["case"]) for row in data] == tags, "case order")
    codes = dict(re.findall(r"def code(\w+) : Code :=\s*([^\n]+)", sources["Examples"]))
    require(sorted(codes) == sorted(tags), "case names")
    table = []
    for tag, row in zip(tags, data):
        words = row["words"].split()
        require(len(words) == len(set(words)) and "∅" in words, tag + " repeated word or missing ∅")
        expected = []
        for word in words:
            if word == "∅":
                expected.append(word)
                continue
            require(set(word) <= set("123456") and sorted(set(word)) == list(word), tag + " invalid word")
            expected.append("{" + ",".join(str(int(c) - 1) for c in word) + "}")
        require(norm(codes[tag]) == "{" + ",".join(expected) + "}", tag + " code mismatch")
        values = [{"2": "2", "3": "3", "infinite": "⊤"}[row[k]]
                  for k in ("open", "closed", "nondegenerate")]
        table.append("VectorIs code" + tag + " " + " ".join(values))
    claim = sources["Dimensions"].split("theorem all_dimensions :", 1)[1].split(":=", 1)[0]
    require(norm(claim) == norm(" ∧ ".join(table)), "combined statement mismatch")
    exact = [name for mod in MODULES if mod.startswith("Data") for name in
             re.findall(r"^theorem (exact\w+) :", sources[mod], re.M)]
    require(len(exact) == len(set(exact)) == 102, "number of exact tests")
    names = ["all_dimensions"] + ["minimum" + tag for tag in tags] + exact
    audit = re.findall(r"^#print axioms NeuralPoly\.(\w+)$", sources["Audit"], re.M)
    require(sorted(audit) == sorted(names), "incomplete audit")
    print("Matched 50 code lists and 150 values against the table.", flush=True)
    return names


def check_log(output, names):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    seen = []
    for line in output.splitlines():
        if not line.strip():
            continue
        result = re.fullmatch(r"'NeuralPoly\.(\w+)' depends on axioms: \[([^\]]+)\]", line)
        require(result, "unexpected audit line " + line)
        require(set(result.group(2).split(", ")) <= allowed, "extra axiom for " + result.group(1))
        seen.append(result.group(1))
    require(sorted(seen) == sorted(names), "missing or duplicate axiom reports")


def run(work, sources, jobs):
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + [
        str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p])
    lean = shutil.which("lean")
    require(lean, "run with lake env python3 replay.py")
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    print(version, flush=True)
    require("version 4.33.1," in version, "wrong Lean version")
    deps = {}
    for mod, body in sources.items():
        (work / (mod + ".lean")).write_text(body, encoding="utf-8")
        imports = set(re.findall(r"^import (\w+)$", body, re.M))
        require(imports and imports <= set(sources) | {"Mathlib"}, mod + " unexpected imports")
        deps[mod] = imports - {"Mathlib"}

    def build(mod):
        result = subprocess.run([lean, "-o", mod + ".olean", mod + ".lean"], cwd=work,
                                env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or (mod != "Audit" and result.stdout.strip()):
            print(result.stdout, flush=True)
        result.check_returncode()
        print("Checked", mod, flush=True)
        return result.stdout

    logs = {}
    with ThreadPoolExecutor(jobs) as pool:
        while len(logs) < len(sources):
            ready = [m for m in MODULES if m not in logs and deps[m] <= logs.keys()]
            require(ready, "import cycle")
            logs.update(zip(ready, pool.map(build, ready)))
    return logs["Audit"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5))
    parser.add_argument("--table-only", action="store_true", help="skip Lean and check just the inputs")
    parser.add_argument("--output", type=Path, help="save the fresh axiom reports")
    args = parser.parse_args()
    sources = {m: (ROOT / (m + ".lean")).read_text(encoding="utf-8") for m in MODULES}
    names = check_inputs(sources)
    if args.table_only:
        return
    with TemporaryDirectory(prefix="neural-codes-", dir=ROOT) as work:
        report = run(Path(work), sources, args.jobs)
    check_log(report, names)
    print("Passed 153 axiom reports covering the joint theorem, 50 triples and 102 realization tests.")
    if args.output:
        args.output.write_text(report, encoding="utf-8")


if __name__ == "__main__":
    main()

