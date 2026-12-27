import pathlib,json,hashlib,re
W=pathlib.Path('.work')
D=W/'zsqrtd-norm-associated-recovered-host';D.mkdir(exist_ok=True)
unit=W/'zsqrtd-norm-unit-recovered-host'
norm=W/'zsqrtd-norm-associated-normmul-checked'
terminal=W/'zsqrtd-norm-associated-terminal-checked'
def sha(x):return hashlib.sha256(x).hexdigest()
def read_receipt(p):
 e=json.loads((p/'evidence.json').read_text())
 for k,f in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:assert sha((p/f).read_bytes())==e['sha256'][k]
 assert len(e['zeroAxiomDeclarations'])==6 and e['receiptSchema']=='peanis/checked-pa/v1' and e['peanis']=='0635186e36a48abecdb8b6631ecef31db10b353a'
 return e,json.loads((p/'task.json').read_text())[1],(p/'Replay.lean').read_text()
ne,normf,normr=read_receipt(norm);te,termf,termr=read_receipt(terminal)
ue,unitf,unitr=read_receipt(W/'zsqrtd-norm-unit-conditional-recovered-checked')
closed=unitf[2]
assert termf[0]=='imp' and termf[1]==normf and termf[2][0]=='imp' and termf[2][1]==closed
target=termf[2][2]
for n,r in [('NormMulLinked',normr),('AssocTerminalLinked',termr)]:
 i=r.index('namespace Replay'); assert sha(r[:i].encode())=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15'
 (D/(n+'.lean')).write_text('import Replay\n\n'+re.sub(r'\bReplay\b',n,r[i:]))
def render_table(target):
 rows=[];seen={}
 def node(*a):
  if a not in seen:seen[a]=len(rows);rows.append(' '.join(map(str,a)))
  return seen[a]
 def tm(t):
  if isinstance(t,int):
   x=node('z')
   for _ in range(t):x=node('s',x)
   return x
  op,*v=t
  if op=='v':return node('v','n'+str(v[0]))
  if op=='s':return node('s',tm(v[0]))
  if op in ('+','*'):return node(op,tm(v[0]),tm(v[1]))
  if op=='pair':
   x=tm(v[0]);y=tm(v[1]);u=node('+',x,y);return node('+',node('*',u,u),x)
  raise ValueError(t)
 def shift(t):
  if isinstance(t,int):return t
  if t[0]=='v':return ['v',t[1]+1]
  return [t[0],*(shift(x) for x in t[1:])]
 def fm(f):
  if f=='bot':return node('bot')
  op,*v=f
  if op=='=':return node('=',tm(v[0]),tm(v[1]))
  if op=='imp':return node('imp',fm(v[0]),fm(v[1]))
  if op=='all':return node('all',fm(v[0]))
  if op=='not':return fm(['imp',v[0],'bot'])
  if op=='and':return fm(['not',['imp',v[0],['not',v[1]]]])
  if op=='ex':return fm(['not',['all',['not',v[0]]]])
  if op in ('lt','le'):return fm(['ex',['=',['+',['s',shift(v[0])] if op=='lt' else shift(v[0]),['v',0]],shift(v[1])]])
  raise ValueError(f)
 assert fm(target)==len(rows)-1
 return '\n'.join(rows)
text='''import Replay
import QuadNormUnitFormal
import NormMulLinked
import AssocTerminalLinked
namespace Peanlib.QuadNormAssociatedFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail AssocTerminalLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "'''+render_table(target)+'''" 
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : AssocTerminalLinked.target = (.imp NormMulLinked.target (.imp Peanlib.QuadNormUnitFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have t : Derives .pa [] (.imp NormMulLinked.target (.imp Peanlib.QuadNormUnitFormal.fullTarget fullTarget)) := terminalExact ▸ AssocTerminalLinked.paProof.2.2
  have h : Derives .pa [] (.imp Peanlib.QuadNormUnitFormal.fullTarget fullTarget) :=
    Derives.app (m := .pa) (a := NormMulLinked.target) NormMulLinked.paProof.2.1 t NormMulLinked.paProof.2.2
  exact Derives.app (m := .pa) (a := Peanlib.QuadNormUnitFormal.fullTarget) Peanlib.QuadNormUnitFormal.fullPA.2.1 h Peanlib.QuadNormUnitFormal.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.QuadNormAssociatedFormal
#print axioms Peanlib.QuadNormAssociatedFormal.fullTargetExact
#print axioms Peanlib.QuadNormAssociatedFormal.fullDerivation
#print axioms Peanlib.QuadNormAssociatedFormal.fullPA
#print axioms Peanlib.QuadNormAssociatedFormal.exportedNegative
'''
(D/'QuadNormAssociatedFormal.lean').write_text(text)
print('exact two antecedents',sha(json.dumps(normf,separators=(',',':')).encode()),sha(json.dumps(closed,separators=(',',':')).encode()),'target',sha(json.dumps(target,separators=(',',':')).encode()))
