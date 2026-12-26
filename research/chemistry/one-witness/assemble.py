"""Rebuild one Lean theorem from six pinned upstream and fourteen new sources.

From a Lean 4.33.1 environment with the matching Mathlib on LEAN_PATH,
run python3 assemble.py PATH_TO_UPSTREAM_CHECKOUT NEW_OUTPUT_DIRECTORY.
Pass --prepare-only to only emit the Lean files and build order.
"""
from pathlib import Path
import argparse
import hashlib
import os
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REV = "7679f7b268b8fc4e36a34b5e242d42ef64efe2d4"
N = "touching-close-packed-atoms-share-four-neighbours"
M = N.replace("-", "_")
S = "S_" + M
ROOT = "R_" + M + "_R1"
WITNESS = ROOT + "_H4_R1"
H = WITNESS + "_H2_R1"
STEM = N + ".R1.H4.R1"
CASES = ["1","21","22","23","31","32","41","42","43"]


def sources(source, path):
    data = {}
    for line in (HERE / path).read_text().splitlines():
        digest, name = line.split("  ")
        b = (source / name).read_bytes()
        if hashlib.sha256(b).hexdigest() != digest:
            raise ValueError(f"Unexpected contents of {name}")
        data[name] = b.decode()
    return data


def assemble(upstream, work):
    files = sources(upstream, "upstream.txt")
    own = sources(HERE, "publish.txt")
    assert len(files) == 6 and len(own) == 14 and not (files.keys() & own.keys())
    files.update(own)
    build = []
    work.mkdir(parents=True, exist_ok=False)

    def write(name, text):
        path = work / (name + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text.rstrip() + "\n")
        build.append(name)

    # Extract the goal as a proposition. The unfinished theorem in the source
    # statement is never copied, compiled or imported by this build.
    data = files["statements/" + N + ".lean"]
    start = "namespace OMA." + S
    body, goal = data[data.index(start):].split("theorem main :")
    goal = goal.split(":= by")[0].rstrip()
    assert goal.startswith("\n    ∀ Z") and goal.endswith(".ncard")
    write("OMAStatements/" + S, "import Mathlib\n-- Original statement by @nlhoahiep\n" +
          body + "def Claim : Prop :=" + goal + "\n\nend OMA." + S)
    ref = "type_of% @OMA." + S + ".main"
    for suffix in [".R1", ".R1.H4.R1", ".R1.H4.R1.H2.R1"] + [
        f".R1.H4.R1.H2.R1.H{i}.R1" for i in (2,3,4)]:
        text = files["reductions/" + N + suffix + ".lean"]
        if suffix == ".R1":
            assert text.count(ref) == 1
            text = text.replace(ref, "OMA." + S + ".Claim")
        write("OMAReductions/R_" + M + suffix.replace(".", "_"), text)

    # Earlier solutions use identical names in their separate submissions.
    for i in (1,2,3):
        text = files[f"proofs/{N}.R1.H{i}.lean"]
        text = text.replace("Dimer", f"DimerProof{i}")
        write(f"Earlier{i}", text.replace("theorem OMA.solution", f"theorem OMA.fromMain{i}"))

    text = files[f"proofs/{STEM}.H1.lean"]
    write("NonPositive", text.replace("RingsCheck", "LowerSiteCheck").replace(
        "theorem OMA.solution", "theorem OMA.nonPositive"))

    def proof(k):
        tags = ".R1".join(".H" + j for j in k)
        return files[f"proofs/{STEM}.H2.R1{tags}.lean"]

    # Factor the common verifier and table out of the eight longer proofs.
    key = "namespace RingsCheck.Shared"
    p = proof("21")
    verifier = p[p.index("import Mathlib"):p.index(key)].strip()
    table = p[p.index(key):p.index("namespace RingsCheck.GroupG21")].strip()
    write("ExtTree", verifier)
    write("ExtTable", "import ExtTree\n" + table)
    positive = "".join(f"import OMAReductions.{H}_H{i}_R1\n" for i in (2,3,4))
    positive += "".join("import CertG" + k + "\n" for k in CASES)
    for k in CASES:
        p = proof(k)
        marker = f"namespace RingsCheck.GroupG{k}"
        cert, end = p[p.rindex(marker):].split("theorem OMA.solution : ")
        if k == "1":
            # G1 predates the optional secondary bucket cuts. With the lower
            # and upper cut fields both zero, the new obligation is trivial.
            t = p[p.index(marker):p.rindex(marker)].strip()
            assert t.replace("RingsCheck.GroupG1","RingsCheck.Shared") == table
            cert = cert.replace("def cfg", "open RingsCheck.Shared\ndef cfg")
            cert = cert.replace("⟩", ", 0, 0, 0⟩", 1)
            end = end.replace("fun _ => hhi⟩","fun _ => hhi,\n"
                              "      fun _ _ => ⟨Nat.zero_le _,fun ne => (ne rfl).elim⟩⟩")
        else:
            assert verifier in p and table in p
        write("CertG" + k, "import ExtTree\nimport ExtTable\n" + cert)
        positive += f"\ntheorem OMA.checkedG{k} : " + end
    write("Positive", positive + f"""
theorem OMA.positive : OMA.{WITNESS}.H2 :=
  OMA.{H}.main OMA.checkedG1
    (OMA.{H}_H2_R1.main OMA.checkedG21 OMA.checkedG22 OMA.checkedG23)
    (OMA.{H}_H3_R1.main OMA.checkedG31 OMA.checkedG32)
    (OMA.{H}_H4_R1.main OMA.checkedG41 OMA.checkedG42 OMA.checkedG43)

#print axioms OMA.positive
""")
    write("Complete", f"""import Earlier1
import Earlier2
import Earlier3
import NonPositive
import Positive

theorem OMA.four_neighbours : OMA.{S}.Claim :=
  OMA.{ROOT}.main OMA.fromMain1 OMA.fromMain2 OMA.fromMain3
    (OMA.{WITNESS}.main OMA.nonPositive OMA.positive)

#print axioms OMA.four_neighbours
#print OMA.{S}.Claim
""")
    (work / "order.txt").write_text("".join(k + "\n" for k in build))
    return build


def compile_all(work, build):
    env = dict(os.environ)
    libs = [str(Path(x).resolve()) for x in env.get("LEAN_PATH","").split(os.pathsep) if x]
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + libs)
    lean = shutil.which(env.get("LEAN","lean"))
    if not lean:
        raise FileNotFoundError("Set LEAN to the Lean 4.33.1 executable")
    version = subprocess.check_output([lean, "--version"], text=True)
    print(version.strip())
    assert "4.33.1" in version
    for i,name in enumerate(build, 1):
        print(f"[{i}/{len(build)}] {name}", flush=True)
        cmd = [lean,"-j1","-DElab.async=false","-DautoImplicit=false",
               "-o",name + ".olean",name + ".lean"]
        p = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        (work / (name + ".log")).write_text(p.stdout)
        if p.returncode or name in ("Positive","Complete"):
            print(p.stdout,flush=True)
        p.check_returncode()
        if name == "Complete":
            assert "'OMA.four_neighbours' depends on axioms: [propext, Classical.choice, Quot.sound]" in p.stdout


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help=f"open-math-agents at {REV}")
    parser.add_argument("work", type=Path, help="New directory for the Lean build")
    parser.add_argument("--prepare-only", action="store_true")
    args = parser.parse_args()
    out = args.work.resolve()
    modules = assemble(args.upstream, out)
    print("Verified twenty input hashes and prepared",len(modules),"modules")
    if not args.prepare_only:
        compile_all(out,modules)
