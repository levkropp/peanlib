from pathlib import Path
import json,re,hashlib
base=Path('.work/nat-carmichael138')
out=base/'composed5';out.mkdir(exist_ok=True)
primary=(base/'full5'/'Replay.lean').read_text(encoding='utf8')
prelude=primary.split('namespace Replay',1)[0]
euler=Path('survey/checked-euler-totient-cohort/evidence')
proj=base/'project'
def formula(p):return json.loads((p/'task.json').read_text())[1]
ft=formula(base/'full5');et=formula(euler);pt=formula(proj)
assert ft[0]=='imp' and pt==['imp',et,ft[1]]
target=ft[2]
(out/'Replay.lean').write_text(primary,encoding='utf8')
for name,path in [('CarmEulerLinked',euler),('CarmEulerProjectLinked',proj)]:
 text=(path/'Replay.lean').read_text(encoding='utf8');p,b=text.split('namespace Replay',1)
 assert p==prelude
 (out/(name+'.lean')).write_text('import Replay\n\n'+re.sub(r'\bReplay\b',name,'namespace Replay'+b),encoding='utf8')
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
import CarmEulerLinked
import CarmEulerProjectLinked
namespace Peanlib.CarmichaelFormal
open Peanis
noncomputable section
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody Replay.target
def expectedFullTarget : Form := peanis_table% "'''
text=header+'\n'.join(nodes)+'"\n'+'''theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl Replay.paProof.2.2 (Derives.app rfl CarmEulerProjectLinked.paProof.2.2 CarmEulerLinked.paProof.2.2)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : '''+typ+''' :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.CarmichaelFormal
#print axioms Peanlib.CarmichaelFormal.fullTargetExact
#print axioms Peanlib.CarmichaelFormal.fullDerivation
#print axioms Peanlib.CarmichaelFormal.fullPA
#print axioms Peanlib.CarmichaelFormal.exportedNegative
'''
(out/'CarmichaelFormal.lean').write_text(text,encoding='utf8')
(out/'full-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n',encoding='utf8')
print('target rows',len(nodes),'shared prelude',hashlib.sha256(prelude.encode()).hexdigest())

