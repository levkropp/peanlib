from pathlib import Path
import json,hashlib,re,shutil
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def dump(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n',encoding='utf-8',newline='\n')
s=Path('render-qr-formal.py').read_text()
ns={};exec(s[s.index('class Rows:'):s.index('ROOT.mkdir(')],ns);Rows=ns['Rows']
prior=Path('qr-formal-release/survey/quadratic-reciprocity-landmark/evidence')
index=read(prior/'component-index.json')
index={k:v for k,v in index.items() if k in ['cutoffproduct','cutoffcount','invariant','euler','wilson','square','nonsquare','euler_criterion','gauss']}
root=Path('qr-two-release/survey/quadratic-reciprocity-two-exact/evidence');out=root/'components'/'terminal';out.mkdir(parents=True,exist_ok=True)
base='survey/quadratic-reciprocity-two-exact/evidence/'
src=Path('graph-scope_qr_two_supplement')
for f in ['Replay.lean','task.json','proof.json','evidence.json']:shutil.copyfile(src/f,out/f)
t=read(src/'task.json');p=read(src/'proof.json');e=read(src/'evidence.json');assert t[:2]==p[:2]
raw=(src/'Replay.lean').read_bytes();off=raw.index(b'namespace Replay');prelude=raw[:off];assert sha(prelude)=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15'
formula=t[1];assert formula[0]=='all'
f=formula[1]
for k in ['gauss','euler_criterion']:
 assert f[0]=='imp' and f[1]==index[k]['dischargedFormula'];f=f[2]
goal=['all',f]
module='QRTwoLinked';linked=b'import Replay\n'+re.sub(rb'\bReplay\b',module.encode(),raw[off:]);(root/(module+'.lean')).write_bytes(linked)
hs={n:sha((src/f).read_bytes()) for n,f in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]};assert all(e['sha256'][n]==x for n,x in hs.items())
rel=base+'components/terminal/'
index['terminal']={'receiptSchema':e['receiptSchema'],'checkerRevision':e['peanis'],'producerCommand':e['verification']['producerCommand'],
'evidence_path':rel+'evidence.json','task_path':rel+'task.json','proof_path':rel+'proof.json','replay_path':rel+'Replay.lean','task_sha256':hs['task'],'proof_sha256':hs['proof'],'replay_sha256':hs['replay'],
'linked_path':base+module+'.lean','linked_sha256':sha(linked),'sharedPreludeSha256':sha(prelude),'zero_axiom_declarations':e['zeroAxiomDeclarations'],'dependencyKeys':['gauss','euler_criterion'],'leadingUniversalsBeforePremises':1,'conditionalFormula':formula,'dischargedFormula':goal,'originalFullTargetFormula':goal}
dump(root/'component-index.json',index);dump(root/'full-target.json',goal)
rows=Rows().table(goal)
formal=f'''import Replay
import QuadraticFormalLinks
import QRGaussLinked
import QRTwoLinked
open Peanis
namespace Peanlib.QRTwoLinks
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def universalBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ _ _ _ => .bot) (fun a _ => a) (fun _ _ => .bot)
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p=>p) (fun _ rec p=>rec (implicationBody p)) n
def fullTarget : Form := .allN (discharge 2 (universalBody QRTwoLinked.target))
def expectedFullTarget : Form := peanis_table% "{rows}"
theorem fullTargetExact : fullTarget=expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.genN (Derives.app (by rfl)
    (Derives.app (by rfl) (Derives.specN (.var 0) (by rfl) QRTwoLinked.paProof.2.2) QRGaussLinked.paProof.2.2)
    Peanlib.QuadraticLinks.fullDerivation)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.QRTwoLinks
#print axioms Peanlib.QRTwoLinks.fullTargetExact
#print axioms Peanlib.QRTwoLinks.fullDerivation
#print axioms Peanlib.QRTwoLinks.fullPA
#print axioms Peanlib.QRTwoLinks.exportedNegative
'''
(root/'QRTwoFormalLinks.lean').write_text(formal,encoding='utf-8',newline='\n')
print(len(index),'components',sha((root/'full-target.json').read_bytes()),sha((root/'QRTwoFormalLinks.lean').read_bytes()))
