"""Regenerate the cases, certify the lower bound and check the witness."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import os
import subprocess
from cases import generate
from completion import encode,reach

HERE = Path(__file__).resolve().parent
SAT = os.environ.get("CADICAL","cadical")


def require(test,why):
    if not test:
        raise ArithmeticError(why)


def witness(size):
    V = range(size)
    expected,w = {47:([94,282,673,32],2805),49:([98,294,744,40],3078)}[size]
    a = [set(map(int,r.split())) for r in (HERE/f"witness{size}.txt").read_text().splitlines()]
    require(len(a)==size,"wrong number of rows")
    for i in V:
        require(len(a[i])==4 and i not in a[i],"wrong degree or loop")
        require(all(j in V and i in a[j] for j in a[i]),"asymmetric edge")
    hist = Counter()
    for i in V:
        seen = {i}
        for k in range(1,5):
            larger = reach(a,i,k)
            hist[k] += len(larger-seen)
            seen = larger
        require(len(seen)==size,"diameter above four")
    require([hist[i] for i in range(1,5)]==[2*t for t in expected],"wrong distance counts")
    require(sum(k*hist[k] for k in hist)==2*w,"wrong Wiener index")
    print(size,"vertices. Symmetric, simple, 4-regular. Unordered counts",expected,"W =",w,flush=True)


def controls(checker,d):
    inp,pr = d/"test.cnf",d/"test.lrat"
    inp.write_text("p cnf 1 2\n1 0\n-1 0\n")
    pr.write_text("3 0 1 2 0\n")
    subprocess.run([checker,inp,pr],check=True,capture_output=True)
    for bad in ["3 0 1 0\n","3 0 1 3 0\n","3 0 1 -2 0\n"]:
        pr.write_text(bad)
        t = subprocess.run([checker,inp,pr],capture_output=True)
        require(t.returncode==1,"broken proof not rejected normally")
    print("One proof control accepted and three corruptions rejected.",flush=True)


def certify(task):
    (checker,lean),core = task
    with TemporaryDirectory() as work:
        path = Path(work)
        inp,pr = path/"graph.cnf",path/"proof.lrat"
        for strong in (False,True):
            formula = encode(core,strong)
            formula.write(inp)
            run = subprocess.run([SAT,"--lrat","--no-binary","-q",inp,pr],
                                 capture_output=True)
            if run.returncode==10:
                continue
            require(run.returncode==20,("unexpected solver exit",run.stderr[:150]))
            # An UNSAT message alone is insufficient. Only the following
            # check of a derivation of the empty clause can close a case.
            result = subprocess.run([checker,inp,pr],capture_output=True)
            require(result.returncode==0 and result.stdout.startswith(b"VERIFIED "),
                    ("proof failure",core,result.stderr[:240]))
            steps = int(result.stdout.split()[1])
            require(steps>0 or () in formula.clauses,"no contradiction")
            if lean:
                audit = subprocess.run([lean,inp,pr],capture_output=True)
                require(audit.returncode==0 and audit.stdout==b"ACCEPTED\n",
                        ("Lean proof failure",core,audit.stderr[:300]))
            return int(strong),steps,hashlib.sha256(inp.read_bytes()).hexdigest()
    raise ArithmeticError(("surviving case",core))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--size",type=int,choices=[47,49])
    parser.add_argument("--lean",action="store_true",
                        help="also execute the Lean standard library checker")
    args = parser.parse_args()
    version = subprocess.run([SAT,"--version"],check=True,capture_output=True,text=True)
    print("CaDiCaL",version.stdout.strip(),flush=True)
    with TemporaryDirectory() as scratch:
        d = Path(scratch)
        checker = d/"rup"
        subprocess.run(["g++","-std=c++17","-O3","-Wall","-Wextra",
                        "-fsanitize=signed-integer-overflow","-fno-sanitize-recover=all",
                        HERE/"rup.cpp","-o",checker],check=True)
        controls(checker,d)
        lean = None
        if args.lean:
            lean = d/"replay"
            subprocess.run(["lean","-j1","-c",d/"replay.c","Replay.lean"],cwd=HERE,check=True)
            subprocess.run(["leanc","-O3","-o",lean,d/"replay.c"],cwd=HERE,check=True)
            inp,pr = d/"test.cnf",d/"test.lrat"
            # The Lean checker can propagate input units automatically.
            # Use a formula without units and remove a necessary hint.
            inp.write_text("p cnf 2 4\n1 -2 0\n-1 -2 0\n1 2 0\n-1 2 0\n")
            pr.write_text("5 -2 0 1 2 0\n6 0 5 3 4 0\n")
            subprocess.run([lean,inp,pr],check=True,capture_output=True)
            pr.write_text("5 -2 0 1 0\n6 0 5 3 4 0\n")
            bad = subprocess.run([lean,inp,pr],capture_output=True)
            require(bad.returncode!=0 and b"Lean checker rejected proof" in bad.stderr,
                    "incomplete proof not rejected by Lean")
            inp.write_text("p cnf 1 2\n1 0\n1 0\n")
            pr.write_text("3 0 1 2 0\n")
            bad = subprocess.run([lean,inp,pr],capture_output=True)
            require(bad.returncode!=0 and b"Lean checker rejected proof" in bad.stderr,
                    "satisfiable control not rejected by Lean")
            print("Lean cross-check enabled. Positive and negative controls passed.",flush=True)
        for size in ([args.size] if args.size else [47,49]):
            run_size(size,(checker,lean),args.jobs)


def run_size(size,checker,jobs):
    witness(size)
    raw,expected = {47:(14740,2166),49:(5375,761)}[size]
    cores = list(generate(size))
    print(raw,"patterns reduced to",len(cores),"distinct inner graphs.",flush=True)
    # Larger numbers of nonempty blocks tend to require more search.
    cores.sort(key=lambda c:-sum(bool(b) for b in c[0]))
    counts = Counter()
    steps = 0
    direct = 0
    fingerprints = []
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for i,(strength,n,h) in enumerate(pool.map(certify,[(checker,c) for c in cores]),1):
            counts[strength] += 1
            steps += n
            direct += (n==0)
            fingerprints.append(h)
            if i%250==0:
                print("Checked",i,flush=True)
    require(sum(counts.values())==expected,"coverage count")
    print("Certified formula counts",counts[0],counts[1])
    print("Formulae already containing an empty clause",direct)
    print("Total proof additions",steps)
    digest = hashlib.sha256("".join(sorted(fingerprints)).encode("ascii")).hexdigest()
    print("Sorted CNF digest",digest)
    print("Completions excluded for all",expected,"patterns.")
    if checker[1]:
        print("Lean checker also accepted all",expected,"formulae.",flush=True)


if __name__=="__main__":
    main()
