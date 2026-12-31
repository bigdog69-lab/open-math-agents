"""Reassemble large gzip files in the sector directory before replay."""
import hashlib
from pathlib import Path

parts = {
    "15-15-36.json.gz": "12caab439760ad07eabbdf293eb52a12b85a4f79d6ae786439dd8b6bea3b7b26",
    "15-17-36.json.gz": "040f295da98753a3a9de260045eceaab918356ea97f1d525790a0688842eb17c"
}
for name, wanted in parts.items():
    path = Path(__file__).parent / 'sector' / name
    data = b''.join(Path(str(path)+'.'+str(j)).read_bytes() for j in (1,2))
    if hashlib.sha256(data).hexdigest() != wanted:
        raise ValueError('Hash mismatch for ' + name)
    if path.exists():
        if path.read_bytes() != data:
            raise FileExistsError('Different existing file at ' + name)
    else:
        with path.open('xb') as out:
            out.write(data)
    print('Verified', name, wanted)
