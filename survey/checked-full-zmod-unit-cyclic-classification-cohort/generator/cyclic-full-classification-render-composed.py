from pathlib import Path
import re,json,hashlib,sys
base=Path('.work');old=base/'cyclic-odd-classification-exact';four=base/'cyclic-four-mul-exact';out=base/'cyclic-full-classification-exact';out.mkdir(exist_ok=True)
keys={'zero':[],'fixed':[],'three8':[],'generic':['unit','uniq'],'eight':['generic','three8'],'fourneg':['strong','eight'],'fourclass':['zero','fixed','fourneg'],'double':[],'forward':['oddclass','fourclass','double'],'backward':['oddclass','fourclass','double'],'terminal':['forward','backward']}
fourkeys=['zero','fixed','three8','generic','eight','fourneg','fourclass']
mods={k:(('FourCyclicLinked_'+('terminal' if k=='fourclass' else k)) if k in fourkeys else 'FullClassLinked_'+k) for k in keys}
oddPackage=base/'cyclic-odd-classification-package'/'survey/checked-odd-modulus-cyclic-classification-cohort/evidence'
oddIndex=json.loads((oddPackage/'component-index.json').read_text())
prior={k:oddIndex[k]['dischargedFormula'] for k in ['unit','uniq','strong']};prior['oddclass']=json.loads((old/'original-full-target.json').read_text())
sources={k:base/('cyclic-four-mul-'+('terminal' if k=='fourclass' else k)+'-checked' if k in fourkeys else 'cyclic-full-classification-'+k+'-checked') for k in keys};sources['zero']=base/'zmod-cyclic-zero-checked';sources['fixed']=base/'zmod-cyclic-fixed-checked';sources['double']=base/'zmod-cyclic-odd-double-checked'
anchor=base/'prime-cyclic-split-exact'/'Replay.lean';prelude=anchor.read_text().split('namespace Replay',1)[0];assert hashlib.sha256(prelude.encode()).hexdigest()=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15'
oldmap=json.loads((oddPackage/'namespace-isolation.json').read_text())['substitution']
mapping={**oldmap,**{m:'FullClassIso'+m for m in mods.values()},'FullClassFormal':'FullClassIsoFormal'}
pat=re.compile(r'\b(?:'+'|'.join(sorted(mapping,key=len,reverse=True))+r')\b')
def write(p,s):
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
def isolate(m):write(out/(mapping[m]+'.lean'),pat.sub(lambda x:mapping[x.group(0)],(out/(m+'.lean')).read_text()))
targets=dict(prior);texts={};proofs={'unit':'Peanlib.OddClassFormal.derive_unit','uniq':'CompositeLinked_uniq.paProof.2.2','strong':'Peanlib.OddClassFormal.derive_strong','oddclass':'Peanlib.OddClassFormal.fullDerivation'}
for key,deps in keys.items():
 rp=sources[key]/'Replay.lean';m=mods[key];assert rp.exists(),key
 target=json.loads((sources[key]/'task.json').read_text())[1]
 for p in deps:
  assert target[0]=='imp' and target[1]==targets[p],(key,p)
  target=target[2]
 targets[key]=target;proofs[key]=m+'.paProof.2.2' if not deps else 'derive_'+key
 s=rp.read_text();pre,bo=s.split('namespace Replay',1);assert pre==prelude,key
 linked='import Replay\n\n'+re.sub(r'\bReplay\b',m,'namespace Replay'+bo)
 if key in fourkeys:assert linked==(four/(m+'.lean')).read_text()
 write(out/(m+'.lean'),linked);isolate(m);texts[key]=s
full=targets['terminal'];assert full==json.loads((base/'cyclic-full-classification-inputs'/'original-full-target.json').read_text());write(out/'original-full-target.json',json.dumps(full,separators=(',',':'))+'\n')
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
header='import OddClassFormal\n'+'\n'.join('import '+m for m in mods.values())+'''\nnamespace Peanlib.FullClassFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
open Peanlib.PrimitiveRootFormal (dropPremises)
'''
defs=[];theorems=[]
for k,deps in keys.items():
 if not deps:continue
 m=mods[k];t='fullTarget' if k=='terminal' else 'target_'+k
 name='fullDerivation' if k=='terminal' else proofs[k]
 defs.append(f'def {t} : Form := dropPremises {len(deps)} {m}.target')
 p=m+'.paProof.2.2'
 for dep in deps:p=f'(Derives.app rfl {p} {proofs[dep]})'
 theorems.append(f'theorem {name} : Derives .pa [] {t} := {p}')
body='\n'.join(defs)+'\ndef expectedFullTarget : Form := peanis_table% "'+'\n'.join(nodes)+'"\ntheorem fullTargetExact : fullTarget = expectedFullTarget := rfl\n'+'\n'.join(theorems)+'\n'
body+='theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩\n'
body+='theorem exportedNegative : '+typ+' := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))\nend\nend Peanlib.FullClassFormal\n'
for n in ['fullTargetExact','derive_generic','derive_eight','derive_fourneg','derive_fourclass','derive_forward','derive_backward','fullDerivation','fullPA','exportedNegative']:body+='#print axioms Peanlib.FullClassFormal.'+n+'\n'
write(out/'FullClassFormal.lean',header+body);isolate('FullClassFormal')
records=[]
for m in [*mods.values(),'FullClassFormal']:
 a=(out/(m+'.lean')).read_bytes();b=(out/(mapping[m]+'.lean')).read_bytes();records.append({'canonical':m+'.lean','canonicalSha256':hashlib.sha256(a).hexdigest(),'namespaced':mapping[m]+'.lean','namespacedSha256':hashlib.sha256(b).hexdigest()})
write(out/'namespace-isolation.json',json.dumps({'substitution':mapping,'files':records},indent=2)+'\n')
write(out/'FullClassExact.lean','''import CyclicFullClassificationSupport
import FullClassIsoFormal
import Lean.Util.CollectAxioms
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
namespace Peanlib.FullClassExact
open Peanlib.CyclicFullClassificationSupport Peanlib.CyclicSupport Peanlib.CyclicOddDoubleSupport Peanlib.ZModInt
theorem cert : Cert := Peanlib.FullClassIsoFormal.exportedNegative
theorem exactSource (n:Nat) : cleanCyclic n ↔ n=0 ∨ n=1 ∨ n=2 ∨ n=4 ∨ ∃ p k:Nat,znatPrime p ∧ cleanOdd p ∧ 1≤k ∧ (n=Nat.pow p k ∨ n=2*Nat.pow p k) := fullIff cert n
end Peanlib.FullClassExact
#print axioms Peanlib.FullClassExact.cert
#print axioms Peanlib.FullClassExact.exactSource
''')
fresh=(old/'OddClassFresh.lean').read_text().replace('import OddClassExact','import FullClassExact').replace('ZMod.isCyclic_units_iff_of_odd','ZMod.isCyclic_units_iff').replace('Peanlib.OddClassExact.exactSource','Peanlib.FullClassExact.exactSource').replace('Peanlib.OddClassIsoFormal.exportedNegative','Peanlib.FullClassIsoFormal.exportedNegative')
lines=fresh.splitlines()
for i,line in enumerate(lines):
 if 'then components :=' in line:lines[i]=line.replace(' then components :=',' || n == `Peanlib.FullClassIsoFormal.fullDerivation || n == `Peanlib.FullClassIsoFormal.derive_fourclass'+''.join(' || n == `'+mapping[m]+'.paProof' for m in mods.values())+' then components :=')
 if 'components.size ==' in line:lines[i]='  unless components.size == 54 do throwError "missing actual formal component PA derivation"'
write(out/'FullClassFresh.lean','\n'.join(lines)+'\n')
print('Full all-moduli target structural rows',len(nodes),'new-to-DAG canonical components',len(keys))
