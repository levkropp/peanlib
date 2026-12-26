from pathlib import Path
import json,re,hashlib,shutil
b=Path('.work');out=b/'prime-cyclic-split-exact';out.mkdir(exist_ok=True)
terminal=b/'prime-cyclic-small-terminal-checked'
components=[
 (b/'euler-period-checked','PrimitiveEulerLinked',[],0),
 (b/'prime-cyclic-rootunity-checked','PrimitiveUnityLinked',[],0),
 (b/'prime-cyclic-orders-checked','PrimitiveOrdersLinked',[],0),
 (b/'zmod-lucas-full-checked','PrimitiveLucasLinked',[],0),
 (b/'prime-cyclic-small-flt-checked','PrimitiveFLTLinked',['PrimitiveEulerLinked'],1),
 (b/'prime-cyclic-small-pp-checked','PrimitivePPLinked',['PrimitiveUnityLinked','PrimitiveFLTLinked','PrimitiveOrdersLinked'],3),
 (b/'prime-cyclic-small-all-checked','PrimitiveAllLinked',['PrimitivePPLinked','PrimitiveOrdersLinked'],2),
 (b/'prime-cyclic-small-reach-checked','PrimitiveReachLinked',[],0)]
raw=(terminal/'Replay.lean').read_text();prefix=raw.split('namespace Replay',1)[0];
if (out/'Replay.lean').exists(): assert (out/'Replay.lean').read_text()==raw
else: shutil.copy2(terminal/'Replay.lean',out/'Replay.lean')
targets={};formula={}
for directory,mod,deps,num in components:
 s=(directory/'Replay.lean').read_text();pre,body=s.split('namespace Replay',1);assert pre==prefix,(directory,'prelude mismatch')
 target=out/(mod+'.lean');linked='import Replay\n\n'+re.sub(r'\bReplay\b',mod,'namespace Replay'+body)
 if target.exists():assert target.read_text()==linked
 else:target.write_text(linked)
 full=json.loads((directory/'task.json').read_text())[1];formula[mod]=full
 for key in deps:
  assert full[0]=='imp' and full[1]==targets[key],(directory,key,'premise mismatch')
  full=full[2]
 targets[mod]=full
full=json.loads((terminal/'task.json').read_text())[1]
for key in ['PrimitiveAllLinked','PrimitiveReachLinked','PrimitiveLucasLinked']:
 assert full[0]=='imp' and full[1]==targets[key],('terminal',key,'premise mismatch');full=full[2]
original=json.loads((b/'prime-cyclic-complete-draft.json').read_text())[1];assert full==original
(out/'original-full-target.json').write_text(json.dumps(original,separators=(',',':'))+'\n')
nodes=[];ids={}
def node(op,*args):
 k=' '.join(map(str,(op,*args)))
 if k not in ids:ids[k]=len(nodes);nodes.append(k)
 return ids[k]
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
  l=sh(a[0]);r=sh(a[1]);l=['s',l] if op=='lt' else l;return fm(['ex',['=',['+',l,['v',0]],r]])
 raise ValueError(f)
assert fm(full)==len(nodes)-1
def unwrap(s):
 while s.startswith('(') and s.endswith(')'):
  depth=0
  for i,c in enumerate(s):
   depth+=(c=='(')-(c==')')
   if depth==0:break
  if i!=len(s)-1:break
  s=s[1:-1].strip()
 return s
def implBody(s):
 s=unwrap(s);depth=0
 for i,c in enumerate(s):
  depth+=(c=='(')-(c==')')
  if depth==0 and c=='→':return s[i+1:].strip()
 raise ValueError('arrow')
typ=raw.split('theorem exportedNegative :',1)[1].split(' :=\n',1)[0].strip()
for _ in range(3):typ=implBody(typ)
(out/'PrimitiveRootFormal.lean').write_text('''import Replay
import PrimitiveEulerLinked
import PrimitiveUnityLinked
import PrimitiveOrdersLinked
import PrimitiveLucasLinked
import PrimitiveFLTLinked
import PrimitivePPLinked
import PrimitiveAllLinked
import PrimitiveReachLinked
namespace Peanlib.PrimitiveRootFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def dropPremises (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n
def fltTarget : Form := dropPremises 1 PrimitiveFLTLinked.target
def ppTarget : Form := dropPremises 3 PrimitivePPLinked.target
def allTarget : Form := dropPremises 2 PrimitiveAllLinked.target
def fullTarget : Form := dropPremises 3 Replay.target
def expectedFullTarget : Form := peanis_table% "'''+ '\n'.join(nodes)+'''"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fltDerivation : Derives .pa [] fltTarget :=
  Derives.app rfl PrimitiveFLTLinked.paProof.2.2 PrimitiveEulerLinked.paProof.2.2
theorem ppDerivation : Derives .pa [] ppTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl PrimitivePPLinked.paProof.2.2 PrimitiveUnityLinked.paProof.2.2) fltDerivation) PrimitiveOrdersLinked.paProof.2.2
theorem allDerivation : Derives .pa [] allTarget :=
  Derives.app rfl (Derives.app rfl PrimitiveAllLinked.paProof.2.2 ppDerivation) PrimitiveOrdersLinked.paProof.2.2
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl Replay.paProof.2.2 allDerivation) PrimitiveReachLinked.paProof.2.2) PrimitiveLucasLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : '''+typ+''' :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end
end Peanlib.PrimitiveRootFormal
#print axioms Peanlib.PrimitiveRootFormal.fullTargetExact
#print axioms Peanlib.PrimitiveRootFormal.fltDerivation
#print axioms Peanlib.PrimitiveRootFormal.ppDerivation
#print axioms Peanlib.PrimitiveRootFormal.allDerivation
#print axioms Peanlib.PrimitiveRootFormal.fullDerivation
#print axioms Peanlib.PrimitiveRootFormal.fullPA
#print axioms Peanlib.PrimitiveRootFormal.exportedNegative
''')
src=b/'zmod-cyclic-exact'
exact=(src/'PrimitiveRootExact.lean').read_text().replace('import PrimitiveRootReplay','import PrimitiveRootFormal').replace('PrimitiveRootPA.Replay.exportedNegative','Peanlib.PrimitiveRootFormal.exportedNegative')
(out/'PrimitiveRootExact.lean').write_text(exact)
for alias in ['cyclicPrime','lucasReverse','lucasIff']:
 s=(src/('PrimitiveRootFresh_'+alias+'.lean')).read_text()
 s=s.replace("let mut exportReached := false","let mut exportReached := false\n  let mut components : Std.HashSet Name := {}")
 s=s.replace("if n == `PrimitiveRootPA.Replay.exportedNegative then exportReached := true","if n == `Peanlib.PrimitiveRootFormal.exportedNegative then exportReached := true\n    if n == `Replay.paProof || n == `PrimitiveEulerLinked.paProof || n == `PrimitiveUnityLinked.paProof || n == `PrimitiveOrdersLinked.paProof || n == `PrimitiveLucasLinked.paProof || n == `PrimitiveFLTLinked.paProof || n == `PrimitivePPLinked.paProof || n == `PrimitiveAllLinked.paProof || n == `PrimitiveReachLinked.paProof || n == `Peanlib.PrimitiveRootFormal.fullDerivation then components := components.insert n")
 s=s.replace("unless exportReached do throwError","unless components.size == 10 do throwError \"missing actual formal component PA derivation\"\n  unless exportReached do throwError")
 (out/('PrimitiveRootFresh_'+alias+'.lean')).write_text(s)
print('composed full target rows',len(nodes),'sharedPreludeSHA',hashlib.sha256(prefix.encode()).hexdigest())
