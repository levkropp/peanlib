from pathlib import Path
import json,hashlib,re,shutil
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def dump(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n',encoding='utf-8',newline='\n')
s=Path('render-qr-formal.py').read_text()
ns={};exec(s[s.index('class Rows:'):s.index('ROOT.mkdir(')],ns);Rows=ns['Rows']
prior=Path('qr-formal-release/survey/quadratic-reciprocity-landmark/evidence')
index=read(prior/'component-index.json');index['reciprocity']=index.pop('terminal')
root=Path('jacobi-release/survey/jacobi-reciprocity-landmark/evidence')
base='survey/jacobi-reciprocity-landmark/evidence/'
for key,source,module,deps in [
 ('prime_list','graph-scope_jacobi_prime_list_bundle','JacobiPrimeListLinked',['euler_criterion','reciprocity']),
 ('terminal','graph-scope_jacobi_full_reciprocity','JacobiFullLinked',['euler_criterion','prime_list'])]:
 out=root/'components'/key;out.mkdir(parents=True,exist_ok=True);src=Path(source)
 for f in ['Replay.lean','task.json','proof.json','evidence.json']:shutil.copyfile(src/f,out/f)
 t=read(src/'task.json');p=read(src/'proof.json');e=read(src/'evidence.json');assert t[:2]==p[:2]
 raw=(src/'Replay.lean').read_bytes();off=raw.index(b'namespace Replay');prelude=raw[:off];assert sha(prelude)=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15'
 formula=t[1];f=formula
 for dep in deps:
  assert f[0]=='imp' and f[1]==index[dep]['dischargedFormula'],key+' '+dep;f=f[2]
 goal=f
 linked=b'import Replay\n\n'+re.sub(rb'\bReplay\b',module.encode(),raw[off:]);(root/(module+'.lean')).write_bytes(linked)
 hs={n:sha((src/f).read_bytes()) for n,f in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]};assert all(e['sha256'][n]==x for n,x in hs.items())
 rel=base+'components/'+key+'/'
 index[key]={'receiptSchema':e['receiptSchema'],'checkerRevision':e['peanis'],'producerCommand':e['verification']['producerCommand'],
 'evidence_path':rel+'evidence.json','task_path':rel+'task.json','proof_path':rel+'proof.json','replay_path':rel+'Replay.lean','task_sha256':hs['task'],'proof_sha256':hs['proof'],'replay_sha256':hs['replay'],
 'linked_path':base+module+'.lean','linked_sha256':sha(linked),'sharedPreludeSha256':sha(prelude),'zero_axiom_declarations':e['zeroAxiomDeclarations'],'dependencyKeys':deps,'leadingUniversalsBeforePremises':0,'conditionalFormula':formula,'dischargedFormula':goal,'originalFullTargetFormula':goal}
dump(root/'component-index.json',index);dump(root/'full-target.json',goal)
rows=Rows().table(goal)
formal=f'''import Replay
import QRFormalLinks
import JacobiPrimeListLinked
import JacobiFullLinked
open Peanis
namespace Peanlib.JacobiLinks
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def primeListTarget : Form := Peanlib.QRLinks.discharge 2 JacobiPrimeListLinked.target
theorem primeListDerivation : Derives .pa [] primeListTarget :=
  Derives.app (by rfl)
    (Derives.app (by rfl) JacobiPrimeListLinked.paProof.2.2 Peanlib.QuadraticLinks.fullDerivation)
    Peanlib.QRLinks.fullDerivation
def fullTarget : Form := Peanlib.QRLinks.discharge 2 JacobiFullLinked.target
def expectedFullTarget : Form := peanis_table% "{rows}"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl)
    (Derives.app (by rfl) JacobiFullLinked.paProof.2.2 Peanlib.QuadraticLinks.fullDerivation)
    primeListDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.JacobiLinks
#print axioms Peanlib.JacobiLinks.primeListDerivation
#print axioms Peanlib.JacobiLinks.fullTargetExact
#print axioms Peanlib.JacobiLinks.fullDerivation
#print axioms Peanlib.JacobiLinks.fullPA
#print axioms Peanlib.JacobiLinks.exportedNegative
'''
(root/'JacobiFormalLinks.lean').write_text(formal,encoding='utf-8',newline='\n')
print(len(index),'components',sha((root/'full-target.json').read_bytes()),sha((root/'JacobiFormalLinks.lean').read_bytes()))
