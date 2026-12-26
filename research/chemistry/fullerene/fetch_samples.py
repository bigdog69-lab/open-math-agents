"""Retrieve House of Graphs nut fullerenes in the published planar code format."""

from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

for row in Path("samples.txt").read_text().splitlines():
    digest, name = row.split()
    assert name.endswith("v.pl") and name[:-4].isdigit()
    url = "https://houseofgraphs.org/data/nuts/fullerenes/Nuts_fullerenes_" + name
    p = Path(name)
    if p.exists():
        b = p.read_bytes()
    else:
        with urlopen(url, timeout=35) as response:
            b = response.read()
    if sha256(b).hexdigest() != digest:
        raise RuntimeError("Unexpected data for " + name)
    if not p.exists():
        p.write_bytes(b)
    print(name, len(b))
