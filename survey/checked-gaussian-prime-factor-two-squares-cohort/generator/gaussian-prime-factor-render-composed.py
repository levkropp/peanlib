from pathlib import Path
import re,json,hashlib,shutil
base=Path('.work');out=base/'gaussian-prime-factor-composed';out.mkdir(exist_ok=True)
keys={'normmul':[],'terminal':['normmul']}
modules={'normmul':'Replay','terminal':'GaussianPrimeFactorLinked'}
sources={'normmul':base/'gaussian-norm-mul-checked','terminal':base/'gaussian-prime-factor-linked-checked'}
raw=(sources['normmul']/'Replay.lean').read_text();prelude=raw.split('namespace Replay',1)[0];assert hashlib.sha256(prelude.encode()).hexdigest()=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15'
targets={};texts={};proofs={}
for key,deps in keys.items():
 s=(sources[key]/'Replay.lean').read_text();pre,bo=s.split('namespace Replay',1);assert pre==prelude,key
 m=modules[key];linked=s if key=='normmul' else 'import Replay\n\n'+re.sub(r'\bReplay\b',m,'namespace Replay'+bo)
 (out/(m+'.lean')).write_text(linked);texts[key]=s
 target=json.loads((sources[key]/'task.json').read_text())[1]
 for p in deps:
  assert target[0]=='imp' and target[1]==targets[p],(key,p)
  target=target[2]
 targets[key]=target
 proofs[key]=m+'.paProof.2.2' if not deps else 'derive_'+key
full=targets['terminal'];(out/'original-full-target.json').write_text(json.dumps(full,separators=(',',':'))+'\n')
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
typ=texts['terminal'].split('theorem exportedNegative :',1)[1].split(' :=\n',1)[0].strip();typ=implBody(typ)
header='\n'.join('import '+m for m in modules.values())+'''\nnamespace Peanlib.GaussianPrimeFactorFormal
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
'''
defs=[];theorems=[]
for k,deps in keys.items():
 if not deps:continue
 m=modules[k];t='fullTarget' if k=='terminal' else 'target_'+k
 name='fullDerivation' if k=='terminal' else proofs[k]
 defs.append(f'def {t} : Form := dropPremises {len(deps)} {m}.target')
 p=m+'.paProof.2.2'
 for dep in deps:p=f'(Derives.app rfl {p} {proofs[dep]})'
 theorems.append(f'theorem {name} : Derives .pa [] {t} := {p}')
body='\n'.join(defs)+'\ndef expectedFullTarget : Form := peanis_table% "'+'\n'.join(nodes)+'"\ntheorem fullTargetExact : fullTarget = expectedFullTarget := rfl\n'+'\n'.join(theorems)+'\n'
body+='theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩\n'
body+='theorem exportedNegative : '+typ+' := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))\nend\nend Peanlib.GaussianPrimeFactorFormal\n'
for n in ['fullTargetExact','fullDerivation','fullPA','exportedNegative']:body+='#print axioms Peanlib.GaussianPrimeFactorFormal.'+n+'\n'
(out/'GaussianPrimeFactorFormal.lean').write_text(header+body)
modnames=[*modules.values(),'GaussianPrimeFactorFormal'];mapping={'Peanis':'GaussianNormMulPA.Peanis','PeanisMeta':'GaussianNormMulPA.PeanisMeta','peanis_table':'gaussian_norm_mul_pa_table','Replay':'GaussianNormMulReplay','GaussianPrimeFactorLinked':'GaussianPrimeFactorIsoGaussianPrimeFactorLinked','GaussianPrimeFactorFormal':'GaussianPrimeFactorIsoGaussianPrimeFactorFormal'}
pat=re.compile(r'\b(?:'+'|'.join(sorted(mapping,key=len,reverse=True))+r')\b')
records=[]
for m in modnames:
 src=out/(m+'.lean');dst=out/(mapping[m]+'.lean');a=src.read_bytes();b=pat.sub(lambda x:mapping[x.group(0)],a.decode()).encode();dst.write_bytes(b);records.append({'canonical':src.name,'canonicalSha256':hashlib.sha256(a).hexdigest(),'namespaced':dst.name,'namespacedSha256':hashlib.sha256(b).hexdigest()})
(out/'namespace-isolation.json').write_text(json.dumps({'substitution':mapping,'files':records},indent=2)+'\n')
print('Gaussian composition structural target rows',len(nodes),'components',len(keys))
