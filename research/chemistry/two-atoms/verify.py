"""Build the search tool, regenerate traces and run independent checks."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--case",type=int,choices=[1,2])
    p.add_argument("--keep",type=Path,help="retain proof traces here for later independent replay")
    args = p.parse_args()
    py = [sys.executable, "-B"]
    subprocess.run(py+[HERE/"controls.py"],check=True)
    with TemporaryDirectory() as temp:
        exe = Path(temp)/"prove"
        subprocess.run([os.environ.get("CXX","g++"),"-std=c++17","-O3","-Wall","-Wextra",
                        "-fsanitize=signed-integer-overflow","-fno-sanitize-recover=all",
                        HERE/"prove.cpp","-o",exe],check=True)
        where = args.keep or Path(temp)
        where.mkdir(exist_ok=True,parents=True)
        for k in ([args.case] if args.case else [1,2]):
            trace = where/f"case{k}.dat"
            if trace.exists():
                raise FileExistsError(trace)
            subprocess.run([exe,str(k),trace],check=True)
            subprocess.run(py+[HERE/"replay.py",str(k),trace],check=True)
    print("All requested geometric exclusions checked.")


if __name__=="__main__":
    main()
