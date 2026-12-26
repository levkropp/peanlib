import pathlib,json,hashlib,re
D=pathlib.Path('.work/eisenstein-gcd-formal')
read=lambda p:p.read_text()
F=lambda name:json.loads(read(D/name/'task.json'))[1]
base,cp,domain,term=map(F,['cubeg-base','coprime','domain','cubeg-main'])
alg=json.loads(read(D/'full-cubeg-algebra-target.json'))
apps=json.loads(read(D/'full-apps-target.json'))
for a in [base,alg,apps,cp,domain]:
 assert term[0]=='imp' and term[1]==a
 term=term[2]
target=term
source=lambda name:read(D/name/'Replay.lean')
prefix=lambda s:s[:s.index('namespace Replay')]
assert prefix(source('euclid'))==prefix(source('cubeg-base'))==prefix(source('cubeg-main'))
for part,module in [('cubeg-base','EisensteinCubeGraphLinked'),('cubeg-main','EisensteinCubeMainLinked')]:
 text=source(part)
 text='import Replay\n\n'+re.sub(r'\bReplay\b',module,text[text.index('namespace Replay'):])
 (D/(module+'.lean')).write_text(text)
src=pathlib.Path('.work/render-eisenstein-gcd.py').read_text()
exec(src[src.index('rows=[]; seen={}'):src.index("formal='''")])
formal='''import Replay
import EisensteinNormLinked
import EisensteinGcdLinked
import EisensteinGcdFormal
import EisensteinCoprimeLinked
import EisensteinGcdAppsLinked
import EisensteinGcdAppsFormal
import EisensteinDomainLinked
import EisensteinCubeAlgebraLinked
import EisensteinCubeAlgebraFormal
import EisensteinCubeGraphLinked
import EisensteinCubeMainLinked

namespace Peanlib.EisensteinCubeMainFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def fullTarget : Form :=
  Peanlib.EisensteinCubeAlgebraFormal.implicationTail
    (Peanlib.EisensteinCubeAlgebraFormal.implicationTail
      (Peanlib.EisensteinCubeAlgebraFormal.implicationTail
        (Peanlib.EisensteinCubeAlgebraFormal.implicationTail
          (Peanlib.EisensteinCubeAlgebraFormal.implicationTail EisensteinCubeMainLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "TABLE"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinCubeMainLinked.target =
    .imp EisensteinCubeGraphLinked.target
      (.imp Peanlib.EisensteinCubeAlgebraFormal.fullTarget
        (.imp Peanlib.EisensteinGcdAppsFormal.fullTarget
          (.imp EisensteinCoprimeLinked.target (.imp EisensteinDomainLinked.target fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h : Derives .pa [] (.imp EisensteinCubeGraphLinked.target
      (.imp Peanlib.EisensteinCubeAlgebraFormal.fullTarget
        (.imp Peanlib.EisensteinGcdAppsFormal.fullTarget
          (.imp EisensteinCoprimeLinked.target (.imp EisensteinDomainLinked.target fullTarget))))) :=
    terminalExact ▸ EisensteinCubeMainLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := EisensteinCubeGraphLinked.target)
    EisensteinCubeGraphLinked.paProof.2.1 h EisensteinCubeGraphLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.EisensteinCubeAlgebraFormal.fullTarget)
    Peanlib.EisensteinCubeAlgebraFormal.fullPA.2.1 h1 Peanlib.EisensteinCubeAlgebraFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.EisensteinGcdAppsFormal.fullTarget)
    Peanlib.EisensteinGcdAppsFormal.fullPA.2.1 h2 Peanlib.EisensteinGcdAppsFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := EisensteinCoprimeLinked.target)
    EisensteinCoprimeLinked.paProof.2.1 h3 EisensteinCoprimeLinked.paProof.2.2
  exact Derives.app (m := .pa) (a := EisensteinDomainLinked.target)
    EisensteinDomainLinked.paProof.2.1 h4 EisensteinDomainLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinCubeMainFormal

#print axioms Peanlib.EisensteinCubeMainFormal.fullTargetExact
#print axioms Peanlib.EisensteinCubeMainFormal.fullDerivation
#print axioms Peanlib.EisensteinCubeMainFormal.fullPA
#print axioms Peanlib.EisensteinCubeMainFormal.exportedNegative
'''.replace('TABLE',table)
(D/'EisensteinCubeMainFormal.lean').write_text(formal)
(D/'full-cubeg-main-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n')
print('independent full graph cube target table rows',len(rows))
