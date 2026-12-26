from pathlib import Path
import json,re,hashlib
b=Path('.work');q=b/'quadratic-exact';d=b/'sum-two-squares-squarefree-exact';d.mkdir(exist_ok=True)
pre=(q/'Replay.lean').read_text().split('namespace Replay',1)[0]
for folder,mod in [(b/'sum-two-squares-crt-checked','SumTwoSquaresCRTLinked'),(b/'sum-two-squares-squarefree-checked','SumTwoSquaresSquarefreeLinked'),(b/'sum-two-squares-divisor-criterion-checked','SumTwoSquaresDivisorLinked')]:
 s=(folder/'Replay.lean').read_text();prefix,body=s.split('namespace Replay',1);assert prefix==pre
 (d/(mod+'.lean')).write_text('import Replay\n\n'+re.sub(r'\bReplay\b',mod,'namespace Replay'+body))
def unwrap(s):
 while s.startswith('(') and s.endswith(')'):
  depth=0
  for i,c in enumerate(s):
   depth+=(c=='(')-(c==')')
   if depth==0: break
  if i!=len(s)-1: break
  s=s[1:-1].strip()
 return s
def implBody(s):
 s=unwrap(s);depth=0
 for i,c in enumerate(s):
  depth+=(c=='(')-(c==')')
  if depth==0 and c=='→':return s[i+1:].strip()
 raise ValueError('arrow')
for folder,mod,link,imps,imports,formal in [
 ('sum-two-squares-squarefree-checked','SumTwoSquaresSquarefreeFormal','SumTwoSquaresSquarefreeLinked',2,['QuadraticNegOneFormal','SumTwoSquaresCRTLinked'],'Derives.app rfl (Derives.app rfl SumTwoSquaresSquarefreeLinked.paProof.2.2 Peanlib.QuadraticNegOneFormal.fullDerivation) SumTwoSquaresCRTLinked.paProof.2.2'),
 ('sum-two-squares-divisor-criterion-checked','SumTwoSquaresDivisorFormal','SumTwoSquaresDivisorLinked',1,['SumTwoSquaresSquarefreeFormal'],'Derives.app rfl SumTwoSquaresDivisorLinked.paProof.2.2 Peanlib.SumTwoSquaresSquarefreeFormal.fullDerivation')]:
 p=b/folder;raw=json.loads((p/'task.json').read_text())[1];full=raw
 for _ in range(imps):assert full[0]=='imp';full=full[2]
 (d/(mod+'-full-target.json')).write_text(json.dumps(full,separators=(',',':'))+'\n')
 nodes=[];ids={}
 def node(op,*args):
  k=' '.join(map(str,(op,*args)));i=ids.get(k)
  if i is None:i=len(nodes);nodes.append(k);ids[k]=i
  return i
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
 s=(p/'Replay.lean').read_text().split('theorem exportedNegative :',1)[1].split(' :=\n',1)[0].strip()
 typ=s
 for _ in range(imps):typ=implBody(typ)
 (d/(mod+'.lean')).write_text(''.join('import '+x+'\n' for x in imports+[link])+f'''namespace Peanlib.{mod}
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def fullTarget : Form := Peanlib.QuadraticLinks.dropPremises {imps} {link}.target
def expectedFullTarget : Form := peanis_table% "'''+ '\n'.join(nodes)+f'''"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  {formal}
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : '''+typ+f''' :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.{mod}
#print axioms Peanlib.{mod}.fullTargetExact
#print axioms Peanlib.{mod}.fullDerivation
#print axioms Peanlib.{mod}.fullPA
#print axioms Peanlib.{mod}.exportedNegative
''')
 print(mod,'independent target rows',len(nodes))
