from pathlib import Path
import re,json,hashlib,sys
base=Path('.work');old=base/'cyclic-composite-exact';out=base/'cyclic-four-mul-exact';out.mkdir(exist_ok=True)
keys={'euler':[],'orders':[],'three':[],'uniq':[],'unit':['euler','orders'],'strong':['three','uniq','unit'],'zero':[],'fixed':[],'three8':[],'generic':['unit','uniq'],'eight':['generic','three8'],'fourneg':['strong','eight'],'terminal':['zero','fixed','fourneg']}
previous=['euler','orders','three','uniq','unit','strong']
modules={k:('CompositeLinked_'+k if k in previous else 'FourCyclicLinked_'+k) for k in keys};modules['euler']='Replay'
sources={k:base/('cyclic-composite-'+k+'-checked' if k in previous else 'cyclic-four-mul-'+k+'-checked') for k in keys};sources['euler']=base/'euler-period-checked';sources['orders']=base/'prime-cyclic-orders-checked';sources['zero']=base/'zmod-cyclic-zero-checked';sources['fixed']=base/'zmod-cyclic-fixed-checked'
raw=(sources['euler']/'Replay.lean').read_text();prelude=raw.split('namespace Replay',1)[0];assert hashlib.sha256(prelude.encode()).hexdigest()=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15'
oldmap=json.loads((old/'namespace-isolation.json').read_text())['substitution']
mapping={**oldmap,**{m:'FourCyclicIso'+m for k,m in modules.items() if k not in previous},'FourMulFormal':'FourCyclicIsoFormal'}
pat=re.compile(r'\b(?:'+'|'.join(sorted(mapping,key=len,reverse=True))+r')\b')
def write(p,s):
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
def isolate(m):
 p=out/(m+'.lean');write(out/(mapping[m]+'.lean'),pat.sub(lambda x:mapping[x.group(0)],p.read_text()))
targets={};texts={};proofs={}
for key,deps in keys.items():
 rp=sources[key]/'Replay.lean';actual=rp.exists()
 if actual:target=json.loads((sources[key]/'task.json').read_text())[1]
 else:target=json.loads((base/'cyclic-four-mul-split-inputs'/(key+'.task.json')).read_text())[1]
 for p in deps:
  assert target[0]=='imp' and target[1]==targets[p],(key,p)
  target=target[2]
 targets[key]=target
 m=modules[key];proofs[key]=m+'.paProof.2.2' if not deps else 'derive_'+key
 if not actual:continue
 s=rp.read_text();pre,bo=s.split('namespace Replay',1);assert pre==prelude,key
 linked=s if key=='euler' else 'import Replay\n\n'+re.sub(r'\bReplay\b',m,'namespace Replay'+bo)
 if key in previous:assert (old/(m+'.lean')).read_text()==linked,key
 else:write(out/(m+'.lean'),linked);isolate(m)
 texts[key]=s
full=targets['terminal'];assert full==json.loads((base/'cyclic-four-mul-split-inputs'/'original-full-target.json').read_text());write(out/'original-full-target.json',json.dumps(full,separators=(',',':'))+'\n')
if len(texts)!=len(keys):print('Available',list(texts),'missing',[k for k in keys if k not in texts]);sys.exit(0)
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
typ=texts['terminal'].split('theorem exportedNegative :',1)[1].split(' :=\n',1)[0].strip()
for _ in keys['terminal']:typ=implBody(typ)
header='\n'.join('import '+m for m in modules.values())+'''\nnamespace Peanlib.FourMulFormal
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
body+='theorem exportedNegative : '+typ+' := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))\nend\nend Peanlib.FourMulFormal\n'
for n in ['fullTargetExact','derive_unit','derive_strong','derive_generic','derive_eight','derive_fourneg','fullDerivation','fullPA','exportedNegative']:body+='#print axioms Peanlib.FourMulFormal.'+n+'\n'
write(out/'FourMulFormal.lean',header+body);isolate('FourMulFormal')
records=[]
for m in [*(m for k,m in modules.items() if k not in previous),'FourMulFormal']:
 a=(out/(m+'.lean')).read_bytes();b=(out/(mapping[m]+'.lean')).read_bytes();records.append({'canonical':m+'.lean','canonicalSha256':hashlib.sha256(a).hexdigest(),'namespaced':mapping[m]+'.lean','namespacedSha256':hashlib.sha256(b).hexdigest()})
write(out/'namespace-isolation.json',json.dumps({'substitution':mapping,'files':records},indent=2)+'\n')
write(out/'FourMulExact.lean','''import CyclicFourMulSupport
import FourCyclicIsoFormal
import Lean.Util.CollectAxioms
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
namespace Peanlib.FourMulExact
open Peanlib.CyclicFourMulSupport Peanlib.CyclicSupport
theorem cert : Cert := Peanlib.FourCyclicIsoFormal.exportedNegative
theorem exactSource (n:Nat) : cleanCyclic (4*n) ↔ n=0 ∨ n=1 := fourMul cert n
end Peanlib.FourMulExact
#print axioms Peanlib.FourMulExact.cert
#print axioms Peanlib.FourMulExact.exactSource
''')
fresh=(old/'CompositeCyclicFresh.lean').read_text().replace('import CompositeCyclicExact','import FourMulExact').replace('ZMod.not_isCyclic_units_of_mul_coprime','ZMod.isCyclic_units_four_mul_iff').replace('Peanlib.CompositeCyclicExact.exactSource','Peanlib.FourMulExact.exactSource').replace('Peanlib.CompositeCyclicIsoCompositeCyclicFormal.exportedNegative','Peanlib.FourCyclicIsoFormal.exportedNegative')
lines=fresh.splitlines()
for i,line in enumerate(lines):
 if 'then components :=' in line:lines[i]='    if '+ ' || '.join('n == `'+mapping[m]+'.paProof' for m in modules.values())+' || n == `Peanlib.FourCyclicIsoFormal.fullDerivation then components := components.insert n'
 if 'components.size ==' in line:lines[i]='  unless components.size == 14 do throwError "missing actual formal component PA derivation"'
write(out/'FourMulFresh.lean','\n'.join(lines)+'\n')
print('Full structural target rows',len(nodes),'all',len(keys),'canonical components')
