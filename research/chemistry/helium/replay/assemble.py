"""Build the Left to Solve helium proof locally from seven pinned sources.

Command-line usage
    python3 assemble.py path/to/checkout
    python3 assemble.py --download

Use a new empty directory for the outputs. Neither mode runs any Lean code.
With --download the only network actions are seven public HTTPS requests.
"""
from pathlib import Path
import argparse
import hashlib
import re
import urllib.request

problem = "helium-hartree-fock-ground-state-unique"
slug = problem.replace("-", "_")
statement = "OMA.S_" + slug
root = "OMA.R_" + slug + "_R1"
comparison = root + "_H2_R1"

official = "lefttosolve2/open-math-agents/90a2c08a876ef4ddfe956b9190bce00b372e14b4/"
fork = "bigdog69-lab/open-math-agents/"
parent = fork + "a6f5d7b8ae8459037dd72430c8a0cc741ec7b9c2/"
tree = "/research/chemistry/helium/"
sources = [
    ("statements/" + problem + ".lean", official, None,
     "d9f29729ed19b77c780be9c719cc9ad4445defdb298adbcd9e5c99ec75ac0261"),
    ("reductions/" + problem + ".R1.lean", official, None,
     "5472b06c52c3197a33a71b0d8d5229444f54baf46657b4aa151492302e3f0053"),
    ("proofs/" + problem + ".R1.H1.lean", official, None,
     "dd13f0cc883317f85990422a0eeac13318fe543da1d2b7b8c9f358a5e5b6265e"),
    ("reductions/" + problem + ".R1.H2.R1.lean", parent, None,
     "06a60dd8e609e131f27ab66434b2c7d0b7ae950cc79af7dead56912203178269"),
    ("proofs/" + problem + ".R1.H2.R1.H1.lean",
     fork + "6131182cb59ecfca5ac47c983b30c8cda572ada8" + tree, "hydrogen/Step.lean",
     "2188b7358b57cda1d20e64516c7f7bf35008fa1321481537fca9a70b8b36b156"),
    ("proofs/" + problem + ".R1.H2.R1.H2.lean",
     fork + "9cf5f4714e0e7d6ab6792a38f5a5671d3b3a44b7" + tree, "minimum/Step.lean",
     "b0f7993e313c4140616f8a03b5fc17a92f5d8e9a7f48730fd185888ccbd0b567"),
    ("proofs/" + problem + ".R1.H2.R1.H3.lean",
     fork + "4fbc8340b1c3b8c2e206e055d5bf69523f7de0b7" + tree, "exchange/Step.lean",
     "76ccdb64492e40d46640f63d714a778b47ac3a3238ff3029db3fe33e42ee4e98"),
]

def collect(checkout):
    docs = []
    for rel, prefix, name, digest in sources:
        if checkout:
            data = (checkout / rel).read_bytes()
        else:
            url = "https://raw.githubusercontent.com/" + prefix + (name or rel)
            with urllib.request.urlopen(url, timeout=90) as handle:
                data = handle.read(2_000_000)
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError("Unexpected content for " + rel)
        docs.append(data.decode("utf-8"))
        print(digest, rel)
    return docs

def only(text, old, new):
    if text.count(old) != 1:
        raise ValueError("Expected one occurrence of " + old)
    return text.replace(old, new)

def save(module, body):
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", body):
        raise ValueError("Unexpected token in " + module)
    with Path(module + ".lean").open("x", encoding="utf-8") as out:
        out.write(body.rstrip() + "\n")

def assemble(docs):
    original, reduction, existence, compare, *steps = docs
    # Preserve the entire target and remove the stub. Re-use the original
    # declaration verbatim when applying both reductions at the end.
    header, tail = original.split("theorem main :\n")
    target, end = tail.split(" := by\n  sorry\n")
    if end.strip() != "end " + statement:
        raise ValueError("Unexpected footer")
    save("HeliumStatement", header + "abbrev closedShell : Prop :=\n" + target + "\n" + end)
    red = only(reduction, "import OMAStatements.S_" + slug, "import HeliumStatement")
    red = only(red, "type_of% @" + statement + ".main", statement + ".closedShell")
    save("HeliumReduction", red)
    imported = "import OMAReductions.R_" + slug + "_R1"
    save("HeliumComparison", only(compare, imported, "import HeliumReduction"))
    # Each input uses OMA.solution. Give each a separate name to avoid
    # collisions, including between shared auxiliary lemmas in the steps.
    existence = only(existence, imported, "import HeliumReduction")
    save("HeliumExistence", only(existence, "OMA.solution", "OMA.restrictedMinimum"))
    for text, name in zip(steps, ["Spectrum", "Overlap", "ExchangeStep"]):
        module = "Helium" + name
        front = imported + "_H2_R1\nimport Mathlib\n"
        text = only(text, front, "import HeliumComparison\nimport Mathlib\n\nnamespace " + module + "\n")
        save(module, only(text, "OMA.solution", "result") + "\nend " + module + "\n")
    save("HeliumTheorem", """-- Left to Solve target by @nlhoahiep. Proof joined by @bigdog69-lab.
-- Uses @Katsurado's reduction and @djinyus's proof of existence.
-- The proof term below replaces the original open statement.
import HeliumExistence
import HeliumSpectrum
import HeliumOverlap
import HeliumExchangeStep

namespace """ + statement + """

open BigOperators MeasureTheory

theorem main :
""" + target + " :=\n  " + root + ".main OMA.restrictedMinimum\n    (" +
         comparison + """.main HeliumSpectrum.result HeliumOverlap.result HeliumExchangeStep.result)

end """ + statement + "\n\n#print axioms " + statement + ".main\n")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    opts = parser.add_mutually_exclusive_group(required=True)
    opts.add_argument("checkout", type=Path, nargs="?")
    opts.add_argument("--download", action="store_true")
    args = parser.parse_args()
    assemble(collect(args.checkout))
