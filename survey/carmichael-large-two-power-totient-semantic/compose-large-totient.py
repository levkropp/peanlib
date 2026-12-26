from pathlib import Path
import json,re,shutil
base=Path('.work/nat-carmichael-two143');out=base/'large-totient-native';out.mkdir(exist_ok=True)
old=base/'composed'
for p in old.iterdir():
 if p.is_file() and p.suffix in ('.lean','.olean') and p.name not in ('FreshSemantic.lean','RawTypeAudit.lean'):shutil.copyfile(p,out/p.name)
anchor=(out/'Replay.lean').read_text(encoding='utf8').split('namespace Replay',1)[0]
raw=(base/'large-totient'/'Replay.lean').read_text(encoding='utf8');prefix,body=raw.split('namespace Replay',1);assert prefix==anchor
(out/'CarmLargeTotientLinked.lean').write_text('import Replay\n\n'+re.sub(r'\bReplay\b','CarmLargeTotientLinked','namespace Replay'+body),encoding='utf8')
task=json.loads((base/'large-totient'/'task.json').read_text(encoding='utf8'))[1];prior=json.loads((old/'full-target.json').read_text(encoding='utf8'))
assert task[0]=='imp' and task[1]==prior
target=task[2]
oldRenderer=Path('.work/nat-carmichael-odd142/compose.py').read_text(encoding='utf8')
exec(oldRenderer[oldRenderer.index('nodes=[];ids={}'):oldRenderer.index('inputs=')])
s='''import CarmTwoFormal
import CarmLargeTotientLinked
namespace Peanlib.CarmLargeTotientFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
open Peanlib.CarmichaelFormal (implicationBody)
def fullTarget : Form := implicationBody CarmLargeTotientLinked.target
def expectedFullTarget : Form := peanis_table% "'''+ '\n'.join(nodes)+'"\n'+'''theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl CarmLargeTotientLinked.paProof.2.2 Peanlib.CarmTwoFormal.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.CarmLargeTotientFormal
#print axioms Peanlib.CarmLargeTotientFormal.fullTargetExact
#print axioms Peanlib.CarmLargeTotientFormal.fullDerivation
#print axioms Peanlib.CarmLargeTotientFormal.fullPA
#print axioms Peanlib.CarmLargeTotientFormal.exportedNegative
'''
(out/'CarmLargeTotientFormal.lean').write_text(s,encoding='utf8');(out/'full-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n',encoding='utf8')
