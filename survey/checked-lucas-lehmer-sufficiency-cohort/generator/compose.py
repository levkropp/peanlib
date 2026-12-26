from pathlib import Path
import json,re,hashlib,shutil
base=Path('.work/lucas-lehmer-pa151');out=base/'composed';out.mkdir(exist_ok=True)
old=Path('survey/checked-odd-prime-power-cyclic-cohort/evidence')
anchor=(base/'final'/'Replay.lean').read_text(encoding='utf8');(out/'Replay.lean').write_text(anchor,encoding='utf8')
sha=lambda x:hashlib.sha256(x.encode()).hexdigest()
pre=anchor.split('namespace Replay',1)[0]
assert sha(pre).startswith('327e70ff0')
for f in ['LegacyBlockSupport.lean','LegacyBlockPinned.lean.txt']:(out/f).write_bytes((old/f).read_bytes())
components={'half':'LLHalfLinked','order':'LLOrderLinked','order-project':'LLOrderProjectionLinked','cardinality':'LLCardinalityLinked'}
for k,module in components.items():
 raw=(base/k/'Replay.lean').read_text(encoding='utf8');p,body=raw.split('namespace Replay',1)
 h=sha(p);assert h in ['327e70ff0b5136e6d43b791bc59cdb3f33d79ee8019f1a39dd6ddf37af036ee','515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'] or h.startswith('327e70ff0')
 imports='import Replay\n'+('import LegacyBlockSupport\n' if h.startswith('515a1eaf') else '')+'\n'
 (out/(module+'.lean')).write_text(imports+re.sub(r'\bReplay\b',module,'namespace Replay'+body),encoding='utf8')
def goal(k):return json.loads((base/k/'task.json').read_text(encoding='utf8'))[1]
full=goal('final');projection=goal('order-project')
assert full[0]=='imp' and full[1]==goal('half')
assert full[2][0]=='imp' and full[2][1]==projection[2] and projection[1]==goal('order')
assert full[2][2][0]=='imp' and full[2][2][1]==goal('cardinality')
target=full[2][2][2]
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

s='''import LLHalfLinked
import LLOrderLinked
import LLOrderProjectionLinked
import LLCardinalityLinked
namespace Peanlib.LucasLehmerSufficiencyFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody (implicationBody (implicationBody Replay.target))
def expectedFullTarget : Form := peanis_table% "'''+ '\n'.join(nodes)+'"\n'+'''theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl Replay.paProof.2.2 LLHalfLinked.paProof.2.2)
    (Derives.app rfl LLOrderProjectionLinked.paProof.2.2 LLOrderLinked.paProof.2.2)) LLCardinalityLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.LucasLehmerSufficiencyFormal
#print axioms Peanlib.LucasLehmerSufficiencyFormal.fullTargetExact
#print axioms Peanlib.LucasLehmerSufficiencyFormal.fullDerivation
#print axioms Peanlib.LucasLehmerSufficiencyFormal.fullPA
#print axioms Peanlib.LucasLehmerSufficiencyFormal.exportedNegative
'''
(out/'LucasLehmerSufficiencyFormal.lean').write_text(s,encoding='utf8')
(out/'full-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n',encoding='utf8')
print('all exact formula premises bound, anchor final checked',sha(pre))
