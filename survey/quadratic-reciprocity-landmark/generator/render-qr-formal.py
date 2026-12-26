from pathlib import Path
import json, hashlib, re, shutil
ROOT=Path('qr-formal-release/survey/quadratic-reciprocity-landmark/evidence')
PRIOR=Path('../../../peanlib-v3-tools/.work/quadratic-split-package/survey/checked-quadratic-criterion-cohort/evidence')
BASE='survey/quadratic-reciprocity-landmark/evidence/'
SHA='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15'
def sha(b):return hashlib.sha256(b).hexdigest()
def dump(p,obj):p.write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n',encoding='utf-8',newline='\n')
def read(p):return json.loads(p.read_bytes())
# Same verified table encoding used by prior Bertrand and Euler formal links.
class Rows:
 def __init__(self):self.rows=[];self.index={}
 def row(self,op,*args):
  r=(op,*args)
  if r not in self.index:self.index[r]=len(self.rows);self.rows.append(r)
  return self.index[r]
 def shift(self,t):
  if isinstance(t,int):return t
  if t[0]=='v':return ['v',t[1]+1]
  return [t[0],*[self.shift(x) for x in t[1:]]]
 def tm(self,t):
  if isinstance(t,int):
   p=self.row('z')
   for _ in range(t):p=self.row('s',p)
   return p
  op,*args=t
  if op=='v':return self.row('v','n'+str(args[0]))
  if op=='s':return self.row(op,self.tm(args[0]))
  assert op in ('+','*')
  return self.row(op,*map(self.tm,args))
 def fm(self,f):
  if f=='bot':return self.row('bot')
  op,*args=f
  if op=='=':return self.row('=',*map(self.tm,args))
  if op=='imp':return self.row('imp',*map(self.fm,args))
  if op=='all':return self.row('all',self.fm(args[0]))
  if op=='not':return self.fm(['imp',args[0],'bot'])
  if op=='and':return self.fm(['not',['imp',args[0],['not',args[1]]]])
  if op=='iff':return self.fm(['and',['imp',args[0],args[1]],['imp',args[1],args[0]]])
  if op=='ex':return self.fm(['not',['all',['not',args[0]]]])
  if op in ('le','lt'):
   lhs,rhs=map(self.shift,args)
   return self.fm(['ex',['=',['+',['s',lhs] if op=='lt' else lhs,['v',0]],rhs]])
  raise Exception('unsupported formula '+op)
 def table(self,f):
  root=self.fm(f);assert root==len(self.rows)-1
  return '\n'.join(' '.join(map(str,r)) for r in self.rows)

ROOT.mkdir(parents=True,exist_ok=True)
index=read(PRIOR/'component-index.json')
index['euler_criterion']=index.pop('terminal')
anchor=(PRIOR/'Replay.lean').read_bytes();prelude=anchor[:anchor.index(b'namespace Replay')]
assert sha(prelude)==SHA
new={
 'gauss':('graph-scope_qr_gauss_power_congruence','QRGaussLinked',[]),
 'eisenstein':('eisenstein-stock/result','QREisensteinLinked',[]),
 'floor':('graph-scope_qr_floor_closed_identity','QRFloorClosedLinked',[]),
 'terminal':('graph-scope_qr_reciprocity_terminal','QRTerminalLinked',['gauss','eisenstein','floor','euler_criterion'])
}
for k,(source,module,deps) in new.items():
 src=Path(source);out=ROOT/'components'/k;out.mkdir(parents=True,exist_ok=True)
 for f in ['Replay.lean','task.json','proof.json','evidence.json']:shutil.copyfile(src/f,out/f)
 t=read(src/'task.json');p=read(src/'proof.json');e=read(src/'evidence.json')
 assert t[:2]==p[:2] and t[0]=='pa'
 hs={n:sha((src/f).read_bytes()) for n,f in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]}
 assert all(e['sha256'][n]==x for n,x in hs.items())
 raw=(src/'Replay.lean').read_bytes();off=raw.index(b'namespace Replay');assert raw[:off]==prelude
 body=re.sub(rb'\bReplay\b',module.encode(),raw[off:])
 linked=b'import Replay\n'+body
 (ROOT/(module+'.lean')).write_bytes(linked)
 formula=t[1];goal=formula
 for d in deps:
  assert goal[0]=='imp' and goal[1]==index[d]['dischargedFormula'],(k,d,'exact antecedent mismatch')
  goal=goal[2]
 rel=BASE+'components/'+k+'/'
 index[k]={'receiptSchema':e['receiptSchema'],'checkerRevision':e['peanis'],'producerCommand':e['verification']['producerCommand'],
  'evidence_path':rel+'evidence.json','task_path':rel+'task.json','proof_path':rel+'proof.json','replay_path':rel+'Replay.lean',
  'task_sha256':hs['task'],'proof_sha256':hs['proof'],'replay_sha256':hs['replay'],'linked_path':BASE+module+'.lean','linked_sha256':sha(linked),
  'sharedPreludeSha256':SHA,'zero_axiom_declarations':e['zeroAxiomDeclarations'],'dependencyKeys':deps,'leadingUniversalsBeforePremises':0,
  'conditionalFormula':formula,'dischargedFormula':goal}
index['terminal']['originalFullTargetFormula']=index['terminal']['dischargedFormula']
dump(ROOT/'component-index.json',index)
dump(ROOT/'full-target.json',index['terminal']['dischargedFormula'])
rows=Rows().table(index['terminal']['dischargedFormula'])
text=f'''import Replay
import QuadraticFormalLinks
import QRGaussLinked
import QREisensteinLinked
import QRFloorClosedLinked
import QRTerminalLinked
open Peanis
namespace Peanlib.QRLinks
noncomputable section
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n

def fullTarget : Form := discharge 4 QRTerminalLinked.target
def expectedFullTarget : Form := peanis_table% "{rows}"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl

theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl)
    (Derives.app (by rfl) (Derives.app (by rfl)
      (Derives.app (by rfl) QRTerminalLinked.paProof.2.2 QRGaussLinked.paProof.2.2)
       QREisensteinLinked.paProof.2.2) QRFloorClosedLinked.paProof.2.2)
    Peanlib.QuadraticLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h => nomatch h))
end
end Peanlib.QRLinks
#print axioms Peanlib.QRLinks.fullTargetExact
#print axioms Peanlib.QRLinks.fullDerivation
#print axioms Peanlib.QRLinks.fullPA
#print axioms Peanlib.QRLinks.exportedNegative
'''
(ROOT/'QRFormalLinks.lean').write_text(text,encoding='utf-8',newline='\n')
print('exact linked components',len(index),'full target',sha((ROOT/'full-target.json').read_bytes()),'formal',sha((ROOT/'QRFormalLinks.lean').read_bytes()))
