"""Read the 50 lists directly from a local copy of arXiv 2108.04995v2."""

import hashlib
import json
import re
import sys
import subprocess
from pathlib import Path


def main(path):
    pdf = Path(path)
    print("PDF SHA-256", hashlib.sha256(pdf.read_bytes()).hexdigest())
    text = subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"]).decode("utf-8")
    if "2108.04995v2" not in text:
        raise ValueError("Expected version 2")
    headings = list(re.finditer(r"(?m)^([AB]\.\d)\. Codes (?:with|of)", text))
    data = {}
    for i, h in enumerate(headings):
        chapter = text[
            h.end() : headings[i + 1].start() if i + 1 < len(headings) else len(text)
        ]
        for number, contents in re.findall(r"\((\d+)\)\s*\{([1-6∅,\s]+)\}", chapter):
            key = f"{h[1]} ({number})"
            if key in data:
                raise ValueError("repeated case")
            data[key] = [w.strip() for w in contents.split(",")]
    rows = json.loads(Path(__file__).with_name("bounds.json").read_text())
    if len(data) != 50 or len(rows) != 50:
        raise ValueError("wrong number of lists")
    for q in rows:
        if sorted(q["words"]) != sorted(data[q["case"]]):
            raise ValueError("word mismatch " + q["case"])
    print("All 50 lists match the printed appendices, including the empty words.")


if __name__ == "__main__":
    main(sys.argv[1])
