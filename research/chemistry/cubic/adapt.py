"""Produce Diameter.lean using djinyus's proof merged in Left to Solve #381328.
Usage: python3 adapt.py path/to/minimum-wiener-cubic-diameter-plus-one.R2.H3.lean
"""
import hashlib
import sys
from pathlib import Path
src = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(src).hexdigest() == '2fc6c791cbb716e58db708f0dfee1f9ef431baefa9e2e4062ee1d9a34543d84c'
text = src.decode()
assert text.count('OMA.') == 3
header = '''import RemoteBound
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/210e7c9561260cba6652df3b222ceccbfa492351/proofs/minimum-wiener-cubic-diameter-plus-one.R2.H3.lean (via LTS Wiki)
-- Credit: @djinyus for the proof, search certificates and their kernel checker.
-- Adaptation by @bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026.
-- Changes are limited to imports, namespace references, spelling out H3
-- and including the definition of D from @vmancier's statement.

namespace RemoteCubic
noncomputable def D (n : ℕ) : ℕ := sInf {d | ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ G.diam = d}
end RemoteCubic

'''
text = text[text.index('-- Step '):]
text = text.replace('open OMA.S_minimum_wiener_cubic_diameter_plus_one in', 'open RemoteCubic in')
text = text.replace('theorem OMA.solution : OMA.R_minimum_wiener_cubic_diameter_plus_one_R2.H3 :=',
'''theorem RemoteCubic.diameter_floor :
    ∀ n : ℕ, Even n → 40 ≤ n → n ≤ 44 → 5 ≤ RemoteCubic.D n :=''')
assert 'OMA.' not in text
Path('Diameter.lean').write_text(header + text)

