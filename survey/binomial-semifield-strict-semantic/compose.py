from pathlib import Path
import json,re,hashlib,sys,shutil
mode=sys.argv[1];base=Path('.work/nat-choose-semi139');out=base/mode
oldName={'upper':'nat_desc_factorial_le_pow','strict':'desc_factorial_strict','lower':'nat_pow_sub_le_desc_factorial'}[mode]
primary=(out/'Replay.lean').read_text(encoding='utf8')
prelude=primary.split('namespace Replay',1)[0]
old=Path('replays')/(oldName+'.lean');text=old.read_text(encoding='utf8')
opre,body=text.split('namespace Replay',1)
hashtext=lambda s:hashlib.sha256(s.encode()).hexdigest()
cs='/- Two independent de Bruijn indices.';ce='end Peanis.Export\n'
def core(p):return p[p.index(cs):p.index(ce)+len(ce)]
assert hashtext(prelude)=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15'
assert hashtext(opre)=='515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'
assert core(prelude)==core(opre)
tail=opre[opre.index(ce)+len(ce):]
assert hashtext(tail)=='760402b1f7411caef8176c7314ab80e9ada4f74b1b2f25fc5456223512c1f186'
legacyNames=['Peanis.ReplayBlock.exactness','Peanis.ReplayBlock.link','Peanis.ReplayBlock.finish']
legacy='import Replay\n\n'+tail+''.join('#print axioms '+n+'\n' for n in legacyNames)
known=Path('survey/checked-zmod-order-prime-closed-semantic')
assert legacy==(known/'LegacyBlockSupport.lean').read_text(encoding='utf8')
(out/'LegacyBlockSupport.lean').write_text(legacy,encoding='utf8')
shutil.copyfile(known/'LegacyBlockPinned.lean.txt',out/'LegacyBlockPinned.lean.txt')
link='import Replay\nimport LegacyBlockSupport\n\n'+re.sub(r'\bReplay\b','ChooseFallingLinked','namespace Replay'+body)
(out/'ChooseFallingLinked.lean').write_text(link,encoding='utf8')
ft=json.loads((out/'task.json').read_text())[1];oldFormula=json.loads((Path('tasks')/(oldName+'.json')).read_text())[1]
assert ft[0]=='imp' and ft[1]==oldFormula
target=ft[2]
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
  l=sh(a[0]);r=sh(a[1]);l=['s',l] if op=='lt' else l
  return fm(['ex',['=',['+',l,['v',0]],r]])
 raise ValueError(f)
assert fm(target)==len(nodes)-1
src=primary.split('theorem exportedNegative :',1)[1].split(' :=\n',1)[0].strip()
def unwrap(s):
 while s.startswith('(') and s.endswith(')'):
  depth=0
  for i,c in enumerate(s):
   depth+=(c=='(')-(c==')')
   if depth==0:break
  if i!=len(s)-1:break
  s=s[1:-1].strip()
 return s
s=unwrap(src);depth=0
for i,c in enumerate(s):
 depth+=(c=='(')-(c==')')
 if depth==0 and c=='→':
  typ=s[i+1:].strip();break
else:raise ValueError('arrow not found')
header='''import Replay
import ChooseFallingLinked
namespace Peanlib.ChooseFormal
open Peanis
noncomputable section
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody Replay.target
def expectedFullTarget : Form := peanis_table% "'''
result=header+'\n'.join(nodes)+'"\n'+'''theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl Replay.paProof.2.2 ChooseFallingLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : '''+typ+''' :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.ChooseFormal
#print axioms Peanlib.ChooseFormal.fullTargetExact
#print axioms Peanlib.ChooseFormal.fullDerivation
#print axioms Peanlib.ChooseFormal.fullPA
#print axioms Peanlib.ChooseFormal.exportedNegative
'''
(out/'ChooseFormal.lean').write_text(result,encoding='utf8')
(out/'full-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n',encoding='utf8')
print(mode,len(nodes),'actual legacy-block and checked prelude identical PA core')
