import pathlib,json,hashlib,re
D=pathlib.Path('.work/eisenstein-gcd-formal')
read=lambda p:p.read_text()
F=lambda name:json.loads(read(D/name/'task.json'))[1]
domain,coprime,terminal=map(F,['domain','coprime','cubeg-algebra'])
assert terminal[0]=='imp' and terminal[1]==domain
assert terminal[2][0]=='imp' and terminal[2][1]==coprime
target=terminal[2][2]
source=lambda name:read(D/name/'Replay.lean')
prefix=lambda s:s[:s.index('namespace Replay')]
assert prefix(source('euclid'))==prefix(source('domain'))==prefix(source('cubeg-algebra'))
for part,module in [('domain','EisensteinDomainLinked'),('cubeg-algebra','EisensteinCubeAlgebraLinked')]:
 text=source(part)
 text='import Replay\n\n'+re.sub(r'\bReplay\b',module,text[text.index('namespace Replay'):])
 (D/(module+'.lean')).write_text(text)
src=pathlib.Path('.work/render-eisenstein-gcd.py').read_text()
exec(src[src.index('rows=[]; seen={}'):src.index("formal='''")])
formal='''import Replay
import EisensteinDomainLinked
import EisensteinCoprimeLinked
import EisensteinCubeAlgebraLinked

namespace Peanlib.EisensteinCubeAlgebraFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail EisensteinCubeAlgebraLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "TABLE"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinCubeAlgebraLinked.target =
    .imp EisensteinDomainLinked.target (.imp EisensteinCoprimeLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h : Derives .pa [] (.imp EisensteinDomainLinked.target (.imp EisensteinCoprimeLinked.target fullTarget)) :=
    terminalExact ▸ EisensteinCubeAlgebraLinked.paProof.2.2
  have first : Derives .pa [] (.imp EisensteinCoprimeLinked.target fullTarget) :=
    Derives.app (a := EisensteinDomainLinked.target) EisensteinDomainLinked.paProof.2.1 h EisensteinDomainLinked.paProof.2.2
  exact Derives.app (a := EisensteinCoprimeLinked.target) EisensteinCoprimeLinked.paProof.2.1 first EisensteinCoprimeLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinCubeAlgebraFormal

#print axioms Peanlib.EisensteinCubeAlgebraFormal.fullTargetExact
#print axioms Peanlib.EisensteinCubeAlgebraFormal.fullDerivation
#print axioms Peanlib.EisensteinCubeAlgebraFormal.fullPA
#print axioms Peanlib.EisensteinCubeAlgebraFormal.exportedNegative
'''.replace('TABLE',table)
(D/'EisensteinCubeAlgebraFormal.lean').write_text(formal)
(D/'full-cubeg-algebra-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n')
print('independent cube algebra target table rows',len(rows))
