from pathlib import Path
import json,hashlib,re,shutil
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def dump(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n',encoding='utf-8',newline='\n')
s=Path('render-qr-formal.py').read_text()
ns={};exec(s[s.index('class Rows:'):s.index('ROOT.mkdir(')],ns);Rows=ns['Rows']
prior=Path('jacobi-supp-release/survey/jacobi-supplementary-semantic/evidence')
index=read(prior/'component-index.json')
index['supplementary']=index.pop('terminal')
index['legendre_signed']=read(Path('legendre-residue-release/survey/legendre-signed-laws-semantic/evidence/component-index.json'))['terminal']
index['jacobi_signed']=read(Path('jacobi-signed-release/survey/jacobi-signed-mul-semantic/evidence/component-index.json'))['terminal']
root=Path('jacobi-negative-release/survey/jacobi-negative-semantic/evidence');out=root/'components'/'terminal';out.mkdir(parents=True,exist_ok=True)
base='survey/jacobi-negative-semantic/evidence/'
src=Path('graph-scope_signed_jacobi_neg_bundle')
for f in ['Replay.lean','task.json','proof.json','evidence.json']:shutil.copyfile(src/f,out/f)
t=read(src/'task.json');p=read(src/'proof.json');e=read(src/'evidence.json');assert t[:2]==p[:2]
raw=(src/'Replay.lean').read_bytes();off=raw.index(b'namespace Replay');prelude=raw[:off];assert sha(prelude)=='515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'
core_start=prelude.index(b'/- Two independent de Bruijn indices.')
core_end=prelude.index(b'end Peanis.Export\n')+len(b'end Peanis.Export\n')
core=prelude[core_start:core_end];coreHash=sha(core);assert coreHash=='b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e'
tail=prelude[core_end:];assert sha(tail)=='760402b1f7411caef8176c7314ab80e9ada4f74b1b2f25fc5456223512c1f186'
official=Path('../bertrand-actual/LegacyBlockPinned.lean.txt').read_bytes();assert sha(official)=='03e3379c04b0ab1b14dbce6705eb627713b33499bd933fdcf3072075b5b3eb21'
assert tail.strip()==official[len(b'import Peanis.Kernel\n'):].strip()
(root/'LegacyBlockPinned.lean.txt').write_bytes(official)
names=['Peanis.ReplayBlock.exactness','Peanis.ReplayBlock.link','Peanis.ReplayBlock.finish']
helper=b'import Replay\n\n'+tail+('\n'.join('#print axioms '+n for n in names)+'\n').encode()
(root/'LegacyBlockSupport.lean').write_bytes(helper)
expected=('\n'.join("'"+n+"' does not depend on any axioms" for n in names)+'\n').encode()
mixed={'kind':'stock-core-v1','coreSha256':coreHash,'legacyBlock':{'sourceKey':'terminal','path':base+'LegacyBlockSupport.lean','sha256':sha(helper),'pinned_source_path':base+'LegacyBlockPinned.lean.txt','pinned_source_sha256':sha(official),'audit_report_path':base+'LegacyBlockSupport.log','audit_report_sha256':sha(expected)}}
dump(root/'composition-prelude.json',mixed)
for entry in index.values():
 entry['sharedCoreSha256']=coreHash;entry['receiptPreludeSha256']=entry['sharedPreludeSha256']

formula=t[1];f=formula
for k in ['supplementary','legendre_signed','jacobi_signed']:
 assert f[0]=='imp' and f[1]==index[k]['dischargedFormula'];f=f[2]
goal=f
module='JacobiNegLinked';linked=b'import Replay\nimport LegacyBlockSupport\n\n'+re.sub(rb'\bReplay\b',module.encode(),raw[off:]);(root/(module+'.lean')).write_bytes(linked)
hs={n:sha((src/f).read_bytes()) for n,f in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]};assert all(e['sha256'][n]==x for n,x in hs.items())
rel=base+'components/terminal/'
index['terminal']={'checkerRevision':e['peanis'],
'evidence_path':rel+'evidence.json','task_path':rel+'task.json','proof_path':rel+'proof.json','replay_path':rel+'Replay.lean','task_sha256':hs['task'],'proof_sha256':hs['proof'],'replay_sha256':hs['replay'],
'linked_path':base+module+'.lean','linked_sha256':sha(linked),'sharedPreludeSha256':sha(prelude),'sharedCoreSha256':coreHash,'receiptPreludeSha256':sha(prelude),'zero_axiom_declarations':e['zeroAxiomDeclarations'],'dependencyKeys':['supplementary','legendre_signed','jacobi_signed'],'leadingUniversalsBeforePremises':0,'conditionalFormula':formula,'dischargedFormula':goal,'originalFullTargetFormula':goal}
dump(root/'component-index.json',index);dump(root/'full-target.json',goal)
rows=Rows().table(goal)
formal=f'''import Replay
import JacobiSuppFormal
import LegendreSignedFormal
import JacobiSignedFormal
import JacobiNegLinked
open Peanis
namespace Peanlib.JacobiNegLinks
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
def fullTarget : Form := discharge 3 JacobiNegLinked.target
def expectedFullTarget : Form := peanis_table% "{rows}"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl)
    (Derives.app (by rfl) (Derives.app (by rfl) JacobiNegLinked.paProof.2.2 Peanlib.JacobiSuppLinks.fullDerivation) Peanlib.LegendreSignedLinks.fullDerivation)
    Peanlib.JacobiSignedLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.JacobiNegLinks
#print axioms Peanlib.JacobiNegLinks.fullTargetExact
#print axioms Peanlib.JacobiNegLinks.fullDerivation
#print axioms Peanlib.JacobiNegLinks.fullPA
#print axioms Peanlib.JacobiNegLinks.exportedNegative
'''
(root/'JacobiNegFormal.lean').write_text(formal,encoding='utf-8',newline='\n')
print(len(index),'components',sha((root/'full-target.json').read_bytes()),sha((root/'JacobiNegFormal.lean').read_bytes()))
