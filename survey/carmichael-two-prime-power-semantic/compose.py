from pathlib import Path
import json,re,shutil
base=Path('.work/nat-carmichael-two143');out=base/'composed';out.mkdir(exist_ok=True)
old=Path('.work/nat-carmichael138/composed')
for p in old.iterdir():
 if p.is_file() and p.suffix in ('.lean','.olean') and p.name not in ('FreshSemantic.lean','RawTypeAudit.lean'):shutil.copyfile(p,out/p.name)
anchor=(out/'Replay.lean').read_text(encoding='utf8').split('namespace Replay',1)[0]
for new,sub in [('CarmTwoOrder','order-core'),('CarmTwoProject','project'),('CarmTwoComplete','complete')]:
 raw=(base/sub/'Replay.lean').read_text(encoding='utf8');prefix,body=raw.split('namespace Replay',1);assert prefix==anchor
 (out/(new+'.lean')).write_text('import Replay\n\n'+re.sub(r'\bReplay\b',new,'namespace Replay'+body),encoding='utf8')
target=json.loads((base/'complete'/'task.json').read_text(encoding='utf8'))[1][2][2]
prior=json.loads(Path('survey/carmichael-dvd-totient-semantic/full-target.json').read_text(encoding='utf8'))
proj=json.loads((base/'project'/'task.json').read_text(encoding='utf8'))[1]
terminal=json.loads((base/'complete'/'task.json').read_text(encoding='utf8'))[1]
assert proj[1]==prior and proj[2]==terminal[2][1]
assert terminal[1]==json.loads((base/'order-core'/'task.json').read_text(encoding='utf8'))[1]
oldRenderer=Path('.work/nat-carmichael-odd142/compose.py').read_text(encoding='utf8')
exec(oldRenderer[oldRenderer.index('nodes=[];ids={}'):oldRenderer.index('inputs=')])
s='''import CarmichaelFormal
import CarmTwoOrder
import CarmTwoProject
import CarmTwoComplete
namespace Peanlib.CarmTwoFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
open Peanlib.CarmichaelFormal (implicationBody)
def fullTarget : Form := implicationBody (implicationBody CarmTwoComplete.target)
def expectedFullTarget : Form := peanis_table% "'''+ '\n'.join(nodes)+'"\n'+'''theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl CarmTwoComplete.paProof.2.2 CarmTwoOrder.paProof.2.2) (Derives.app rfl CarmTwoProject.paProof.2.2 Peanlib.CarmichaelFormal.fullDerivation)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.CarmTwoFormal
#print axioms Peanlib.CarmTwoFormal.fullTargetExact
#print axioms Peanlib.CarmTwoFormal.fullDerivation
#print axioms Peanlib.CarmTwoFormal.fullPA
#print axioms Peanlib.CarmTwoFormal.exportedNegative
'''
(out/'CarmTwoFormal.lean').write_text(s,encoding='utf8');(out/'full-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n',encoding='utf8')
