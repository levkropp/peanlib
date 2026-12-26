import pathlib,json,hashlib,re
D=pathlib.Path('.work/eisenstein-gcd-formal')
read=lambda p:p.read_text()
F=lambda name:json.loads(read(D/name/'task.json'))[1]
gcd=json.loads(read(D/'full-target.json'))
coprime,norm,terminal=map(F,['coprime','norm','applications'])
assert terminal[0]=='imp' and terminal[1]==gcd
assert terminal[2][0]=='imp' and terminal[2][1]==coprime
assert terminal[2][2][0]=='imp' and terminal[2][2][1]==norm
target=terminal[2][2][2]
source=lambda name:read(D/name/'Replay.lean')
prefix=lambda s:s[:s.index('namespace Replay')]
assert prefix(source('euclid'))==prefix(source('coprime'))==prefix(source('applications'))
for part,module in [('coprime','EisensteinCoprimeLinked'),('applications','EisensteinGcdAppsLinked')]:
 text=source(part)
 text='import Replay\n\n'+re.sub(r'\bReplay\b',module,text[text.index('namespace Replay'):])
 (D/(module+'.lean')).write_text(text)
# Reuse only the independent raw-formula renderer definition, not any prior rendered target.
src=pathlib.Path('.work/render-eisenstein-gcd.py').read_text()
render=src[src.index('rows=[]; seen={}'):src.index("formal='''")]
exec(render)
formal='''import Replay
import EisensteinNormLinked
import EisensteinGcdLinked
import EisensteinGcdFormal
import EisensteinCoprimeLinked
import EisensteinGcdAppsLinked

namespace Peanlib.EisensteinGcdAppsFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def fullTarget : Form :=
  Peanlib.EisensteinGcdFormal.implicationTail
    (Peanlib.EisensteinGcdFormal.implicationTail
      (Peanlib.EisensteinGcdFormal.implicationTail EisensteinGcdAppsLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "TABLE"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinGcdAppsLinked.target =
    .imp Peanlib.EisensteinGcdFormal.fullTarget
      (.imp EisensteinCoprimeLinked.target (.imp EisensteinNormLinked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h : Derives .pa [] (.imp Peanlib.EisensteinGcdFormal.fullTarget
      (.imp EisensteinCoprimeLinked.target (.imp EisensteinNormLinked.target fullTarget))) :=
    terminalExact ▸ EisensteinGcdAppsLinked.paProof.2.2
  have first : Derives .pa [] (.imp EisensteinCoprimeLinked.target (.imp EisensteinNormLinked.target fullTarget)) :=
    Derives.app (a := Peanlib.EisensteinGcdFormal.fullTarget)
      Peanlib.EisensteinGcdFormal.fullPA.2.1 h Peanlib.EisensteinGcdFormal.fullDerivation
  have second : Derives .pa [] (.imp EisensteinNormLinked.target fullTarget) :=
    Derives.app (a := EisensteinCoprimeLinked.target) EisensteinCoprimeLinked.paProof.2.1 first EisensteinCoprimeLinked.paProof.2.2
  exact Derives.app (a := EisensteinNormLinked.target) EisensteinNormLinked.paProof.2.1 second EisensteinNormLinked.paProof.2.2

theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinGcdAppsFormal

#print axioms Peanlib.EisensteinGcdAppsFormal.fullTargetExact
#print axioms Peanlib.EisensteinGcdAppsFormal.fullDerivation
#print axioms Peanlib.EisensteinGcdAppsFormal.fullPA
#print axioms Peanlib.EisensteinGcdAppsFormal.exportedNegative
'''.replace('TABLE',table)
(D/'EisensteinGcdAppsFormal.lean').write_text(formal)
(D/'full-apps-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n')
print('independent target table rows',len(rows))
