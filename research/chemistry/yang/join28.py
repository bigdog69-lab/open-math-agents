"""Join and verify the two halves of the 19+9 certificate."""
from pathlib import Path
from hashlib import sha256


def join(root):
    path = root / "19-9.json.gz"
    data = b"".join((root / (path.name + suffix)).read_bytes() for suffix in (".1", ".2"))
    if sha256(data).hexdigest() != "dfcd2b2f042e094602018b78a1612cd997d5bc91281724cb8eafef3dc617cf42":
        raise ValueError("The two parts do not match the verified certificate")
    if path.exists():
        if path.read_bytes() != data:
            raise FileExistsError("Refusing to replace a different file")
    else:
        with path.open("xb") as out:
            out.write(data)
    print("Verified", path.name, len(data), "bytes")


if __name__ == "__main__":
    join(Path(__file__).resolve().parent / "uniform")
