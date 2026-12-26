from pathlib import Path
import json
b=Path('.work/lucas-order-semantic156');out=b/'composed';old=Path('.work/lucas-lehmer-pa151');read=lambda p:p.read_text(encoding='utf8');goal=lambda path:json.loads(read(path/'task.json'))[1];terminal=goal(b/'terminal');assert terminal[1]==goal(old/'half');assert terminal[2][1]==goal(old/'order-project')[2];assert goal(old/'order-project')[1]==goal(old/'order');target=terminal[2][2];nodes=[];ids={}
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

s='''import LLOrderHalfLinked
import LLOrderLeastLinked
import LLOrderProjectionLinked
namespace Peanlib.LucasOrderFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 65536
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody (implicationBody Replay.target)
def expectedFullTarget : Form := peanis_table% "'''+ '\n'.join(nodes)+'"\n'+'''theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl Replay.paProof.2.2 LLOrderHalfLinked.paProof.2.2)
    (Derives.app rfl LLOrderProjectionLinked.paProof.2.2 LLOrderLeastLinked.paProof.2.2)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.LucasOrderFormal
#print axioms Peanlib.LucasOrderFormal.fullTargetExact
#print axioms Peanlib.LucasOrderFormal.fullDerivation
#print axioms Peanlib.LucasOrderFormal.fullPA
#print axioms Peanlib.LucasOrderFormal.exportedNegative
''';(out/'LucasOrderFormal.lean').write_text(s,encoding='utf8');(out/'full-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n',encoding='utf8')
