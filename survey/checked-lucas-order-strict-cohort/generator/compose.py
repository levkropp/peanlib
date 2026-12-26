from pathlib import Path
import json,re,hashlib
b=Path('.work/lucas-order-strict153');out=b/'composed';read=lambda p:p.read_text(encoding='utf8');sha=lambda s:hashlib.sha256(s.encode()).hexdigest();old=Path('.work/lucas-lehmer-pa151')
def goal(p):return json.loads(read(p/'task.json'))[1]
terminal=goal(b/'terminal');target=terminal
assert terminal[1]==goal(old/'half');assert terminal[2][1]==goal(old/'order-project')[2];assert goal(old/'order-project')[1]==goal(old/'order')
if (b/'strict-cardinality/task.json').exists():assert terminal[2][2][1]==goal(b/'strict-cardinality')
for _ in range(3):target=target[2]
nodes=[];ids={}
def node(op,*args):
 x=' '.join(map(str,(op,*args)))
 if x not in ids:ids[x]=len(nodes);nodes.append(x)
 return ids[x]
def sh(t):
 if isinstance(t,int):return t
 if t[0]=='v':return ['v',t[1]+1]
 return [t[0],*[sh(x) for x in t[1:]]]
def tm(t):
 if isinstance(t,int):
  i=node('z')
  for _ in range(t):i=node('s',i)
  return i
 op,*a=t
 if op=='v':return node('v','n'+str(a[0]))
 return node(op,*[tm(x) for x in a])
def fm(f):
 if f=='bot':return node('bot')
 op,*a=f
 if op=='=':return node('=',tm(a[0]),tm(a[1]))
 if op=='imp':return node('imp',fm(a[0]),fm(a[1]))
 if op=='all':return node('all',fm(a[0]))
 if op=='not':return fm(['imp',a[0],'bot'])
 if op=='and':return fm(['not',['imp',a[0],['not',a[1]]]])
 if op=='iff':return fm(['and',['imp',a[0],a[1]],['imp',a[1],a[0]]])
 if op=='ex':return fm(['not',['all',['not',a[0]]]])
 if op in ['le','lt']:
  l=sh(a[0]);r=sh(a[1]);l=['s',l] if op=='lt' else l
  return fm(['ex',['=',['+',l,['v',0]],r]])
 raise ValueError(f)
assert fm(target)==len(nodes)-1

s='''import LLStrictHalfLinked
import LLStrictOrderLinked
import LLStrictOrderProjectionLinked
import LLStrictCardLinked
namespace Peanlib.LucasStrictOrderFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 65536
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody (implicationBody (implicationBody Replay.target))
def expectedFullTarget : Form := peanis_table% "'''+ '\n'.join(nodes)+'"\n'+'''theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl Replay.paProof.2.2 LLStrictHalfLinked.paProof.2.2)
    (Derives.app rfl LLStrictOrderProjectionLinked.paProof.2.2 LLStrictOrderLinked.paProof.2.2)) LLStrictCardLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.LucasStrictOrderFormal
#print axioms Peanlib.LucasStrictOrderFormal.fullTargetExact
#print axioms Peanlib.LucasStrictOrderFormal.fullDerivation
#print axioms Peanlib.LucasStrictOrderFormal.fullPA
#print axioms Peanlib.LucasStrictOrderFormal.exportedNegative
'''
(out/'LucasStrictOrderFormal.lean').write_text(s,encoding='utf8');(out/'full-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n',encoding='utf8');print('full strict order target bound to canonical half/order/strict card formulas')
