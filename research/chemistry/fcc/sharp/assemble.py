"""Assemble the H3-only file against the reduction proposed in PR #379200."""
from pathlib import Path
import re
root=Path(__file__).resolve().parent
mods=(root/'modules.txt').read_text().splitlines()
ns='R_truncated_octahedron_clusters_most_contacts_R1_H1_R1'
s=(root/'Targets.lean').read_text()
preamble=s.split('-- Original')[0].strip()
fc=s[s.index('namespace OMA.S_fcc_'):s.index('namespace OMA.S_truncated_')].strip()
result=[f'import OMAReductions.{ns}',preamble,"""
-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/422164
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379200
/-!
# Uniform FCC contact bound for the H3 proposal

This file adapts the projection and fitted-polytope estimates in @JB-EE's
refutation of eventual FCC optimality. We use every sufficiently large
population and replace the final obstruction by a recentered tangent
and an arithmetic correction. No closure assumption on the input is
needed. The FCC definitions below are by @vmancier.
-/
""",fc]
for name in mods:
 if name in ['Targets.lean','Rows.lean','Exact.lean','Threshold.lean','Truncated.lean','Rigidity.lean','Twin.lean','Patch.lean','Interval.lean','Density.lean','Audit.lean']:
  continue
 t=(root/name).read_text()
 t=re.sub(r'^import [^\n]+\n','',t,flags=re.M).strip()
 if name=='Sites.lean':
  t=t.split('namespace OMA.'+ns)[0].rstrip()
 result.append(t)
result.append(f"""theorem OMA.solution : OMA.{ns}.H3 := by
  refine ⟨FCC.N₀, ?_⟩
  intro A hA hEven _
  exact FCC.Cells.integer_sites A hA hEven
""")
data='\n\n'.join(result)
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b',data)
assert data.count('theorem OMA.solution')==1
assert 'theorem main' not in data
print(len(data.encode()), 'bytes')
(root/'Candidate.lean').write_text(data)
