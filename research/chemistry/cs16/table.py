"""Extract the 6-integer rows expected by the separate C++ verifier."""
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
data = json.loads(Path(__file__).with_name("answer.json").read_text())
assert type(data["denominator"]) is int and data["denominator"] == 10**18 and data["system"] == "CS16"
assert data["section"] == dict(y=1, direction=-1)
assert all(type(k) is int for k in data["section"].values())
assert all(type(k) is int for row in data["transition"] for k in row)
n = len(data["boxes"])
assert data["transition"] == [
    [int(j == (i-1)%n or i == j == 0) for j in range(n)] for i in range(n)]
print(n)
for b in data["boxes"]:
    x,z = b["center"]
    u,w = b["exit"]
    v,zero = b["entry"]
    assert all(type(k) is int for k in (x,z,u,w,v,zero,b["time"]))
    assert zero == 0
    print(x,z,u,w,v,b["time"])
