from pathlib import Path
import json,re,hashlib,shutil
base=Path('.work/nat-carmichael-odd142');out=base/'composed';out.mkdir(exist_ok=True)
old=Path('survey/checked-odd-prime-power-cyclic-cohort/evidence')
idx=json.loads((old/'component-index.json').read_text(encoding='utf8'))
deps=['totient','totientval','cpower','euler']
seen=set();order=[]
def visit(k):
 if k in seen:return
 for d in idx[k]['dependencyKeys']:visit(d)
 seen.add(k);order.append(k)
for k in deps:visit(k)
assert len(order)==24 and 'primitive' in seen
# exactly copied previously audited linked sources, sharing the earlier checked Replay anchor
for k in order:
 x=Path(idx[k]['linked_path']);(out/x.name).write_bytes(x.read_bytes())
pre=json.loads((old/'composition-prelude.json').read_text(encoding='utf8'))
for f in ['LegacyBlockSupport.lean','LegacyBlockPinned.lean.txt']:(out/f).write_bytes((old/f).read_bytes())
prim=Path('survey/checked-prime-primitive-root-cohort/evidence/PrimitiveRootFormal.lean')
(out/prim.name).write_bytes(prim.read_bytes())
ft=json.loads((base/'pa'/'task.json').read_text(encoding='utf8'))[1]
target=ft
for k in deps:
 assert target[0]=='imp' and target[1]==idx[k]['dischargedFormula'],k
 target=target[2]
raw=(base/'pa'/'Replay.lean').read_text(encoding='utf8');prefix,body=raw.split('namespace Replay',1)
anchor=(out/'Replay.lean').read_text(encoding='utf8').split('namespace Replay',1)[0]
assert prefix==anchor
linked='import Replay\n\n'+re.sub(r'\bReplay\b','CarmOddLinked','namespace Replay'+body)
(out/'CarmOddLinked.lean').write_text(linked,encoding='utf8')
priorFormal=(old/'PrimePowerCyclicFormal.lean').read_text(encoding='utf8')
localNames=['pascal','choose','term','prefix','power','lift','order','totientval','totient']
defs=[];ths=[]
for k in localNames:
 defs.append(re.search(r'(?m)^def target_'+k+r' : Form := .*$',priorFormal).group(0))
 ths.append(re.search(r'(?m)^theorem derive_'+k+r' : Derives .pa \[\] target_'+k+r' := .*$',priorFormal).group(0))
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
inputs='import PrimitiveRootFormal\n'+''.join('import '+Path(idx[k]['linked_path']).stem+'\n' for k in order if Path(idx[k]['linked_path']).stem.startswith('PrimePowerLinked'))+'import CarmOddLinked\n'
result=inputs+'''namespace Peanlib.CarmOddFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
open Peanlib.PrimitiveRootFormal (dropPremises)
'''+ '\n'.join(defs)+'\n'+'\n'.join(ths)+'\n'+'''def fullTarget : Form := dropPremises 4 CarmOddLinked.target
def expectedFullTarget : Form := peanis_table% "'''+ '\n'.join(nodes)+'"\n'+'''theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl CarmOddLinked.paProof.2.2 derive_totient) derive_totientval) PrimePowerLinked_cpower.paProof.2.2) PrimitiveEulerLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.CarmOddFormal
#print axioms Peanlib.CarmOddFormal.fullTargetExact
#print axioms Peanlib.CarmOddFormal.fullDerivation
#print axioms Peanlib.CarmOddFormal.fullPA
#print axioms Peanlib.CarmOddFormal.exportedNegative
'''
(out/'CarmOddFormal.lean').write_text(result,encoding='utf8')
(out/'full-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n',encoding='utf8')
print('reachable actual prior components',order)
build=['Replay','LegacyBlockSupport']+[Path(idx[k]['linked_path']).stem for k in order if k!='primitive']+['PrimitiveRootFormal','CarmOddLinked','CarmOddFormal']
(out/'build-order.txt').write_text('\n'.join(build)+'\n',encoding='utf8')
(out/'prior-order.json').write_text(json.dumps(order)+'\n',encoding='utf8')
print('stock compile',len(build),'actual modules')
