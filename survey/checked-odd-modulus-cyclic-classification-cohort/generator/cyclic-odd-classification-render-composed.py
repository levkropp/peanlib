from pathlib import Path
import re,json,hashlib,sys
base=Path('.work');old=base/'prime-power-split-exact';composite=base/'cyclic-composite-exact';out=base/'cyclic-odd-classification-exact';out.mkdir(exist_ok=True)
keys={'three':[],'uniq':[],'unit':['euler','orders'],'strong':['three','uniq','unit'],'expbound':[],'forward':['orders','strong','expbound'],'terminal':['primepower','forward']}
mods={k:('CompositeLinked_'+k if k in ['three','uniq','unit','strong'] else 'OddClassLinked_'+k) for k in keys}
prior={'euler':json.loads((base/'euler-period-checked'/'task.json').read_text())[1],'orders':json.loads((base/'prime-cyclic-orders-checked'/'task.json').read_text())[1],'primepower':json.loads((old/'original-full-target.json').read_text())}
sources={k:base/('cyclic-composite-'+k+'-checked' if k in ['three','uniq','unit','strong'] else 'cyclic-odd-classification-'+k+'-checked') for k in keys}
anchor=base/'prime-cyclic-split-exact'/'Replay.lean';prelude=anchor.read_text().split('namespace Replay',1)[0];assert hashlib.sha256(prelude.encode()).hexdigest()=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15'
sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
CORE_START='/- Two independent de Bruijn indices.';CORE_END='end Peanis.Export\n'
CORE_SHA='b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e'
def core(s):return s[s.index(CORE_START):s.index(CORE_END)+len(CORE_END)]
rootcore=core(prelude);assert sha(rootcore)==CORE_SHA
PRELUDES={'327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15':'checked','515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19':'legacy-block','41d63c8a5983667fa4ac313f08ca7589d32233af054705ffc0f8b1d09dcb583f':'legacy-plain'}
oldmap=json.loads((base/'prime-power-composed-package'/'survey/checked-odd-prime-power-cyclic-cohort/evidence/namespace-isolation.json').read_text())['substitution']
mapping={**oldmap,**{m:'OddClassIso'+m for m in mods.values()},'OddClassFormal':'OddClassIsoFormal'}
pat=re.compile(r'\b(?:'+'|'.join(sorted(mapping,key=len,reverse=True))+r')\b')
def write(p,s):
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
def isolate(m):write(out/(mapping[m]+'.lean'),pat.sub(lambda x:mapping[x.group(0)],(out/(m+'.lean')).read_text()))
targets=dict(prior);texts={};proofs={'euler':'PrimitiveEulerLinked.paProof.2.2','orders':'PrimitiveOrdersLinked.paProof.2.2','primepower':'Peanlib.PrimePowerCyclicFormal.fullDerivation'}
for key,deps in keys.items():
 rp=sources[key]/'Replay.lean';actual=rp.exists();m=mods[key]
 if actual:target=json.loads((sources[key]/'task.json').read_text())[1]
 else:target=json.loads((base/'cyclic-odd-classification-split-inputs'/(key+'.task.json')).read_text())[1]
 for p in deps:
  assert target[0]=='imp' and target[1]==targets[p],(key,p)
  target=target[2]
 targets[key]=target;proofs[key]=m+'.paProof.2.2' if not deps else 'derive_'+key
 if not actual:continue
 s=rp.read_text();pre,bo=s.split('namespace Replay',1);kind=PRELUDES[sha(pre)];assert core(pre)==rootcore,key
 if kind=='legacy-block':assert sha(pre.split(CORE_END,1)[1])=='760402b1f7411caef8176c7314ab80e9ada4f74b1b2f25fc5456223512c1f186'
 linked='import Replay\n'+('import LegacyBlockSupport\n' if kind=='legacy-block' else '')+'\n'+re.sub(r'\bReplay\b',m,'namespace Replay'+bo)
 if key in ['three','uniq','unit','strong']:assert linked==(composite/(m+'.lean')).read_text()
 write(out/(m+'.lean'),linked);isolate(m);texts[key]=s
full=targets['terminal'];assert full==json.loads((base/'cyclic-odd-classification-split-inputs'/'original-full-target.json').read_text());write(out/'original-full-target.json',json.dumps(full,separators=(',',':'))+'\n')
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
header='import PrimePowerCyclicFormal\n'+'\n'.join('import '+m for m in mods.values())+'''\nnamespace Peanlib.OddClassFormal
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
body+='theorem exportedNegative : '+typ+' := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))\nend\nend Peanlib.OddClassFormal\n'
for n in ['fullTargetExact','derive_unit','derive_strong','derive_forward','fullDerivation','fullPA','exportedNegative']:body+='#print axioms Peanlib.OddClassFormal.'+n+'\n'
write(out/'OddClassFormal.lean',header+body);isolate('OddClassFormal')
records=[]
for m in [*mods.values(),'OddClassFormal']:
 a=(out/(m+'.lean')).read_bytes();b=(out/(mapping[m]+'.lean')).read_bytes();records.append({'canonical':m+'.lean','canonicalSha256':hashlib.sha256(a).hexdigest(),'namespaced':mapping[m]+'.lean','namespacedSha256':hashlib.sha256(b).hexdigest()})
write(out/'namespace-isolation.json',json.dumps({'substitution':mapping,'files':records},indent=2)+'\n')
write(out/'OddClassExact.lean','''import CyclicOddClassificationSupport
import OddClassIsoFormal
import Lean.Util.CollectAxioms
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
namespace Peanlib.OddClassExact
open Peanlib.CyclicOddClassificationSupport Peanlib.CyclicSupport Peanlib.CyclicOddDoubleSupport Peanlib.ZModInt
theorem cert : Cert := Peanlib.OddClassIsoFormal.exportedNegative
theorem exactSource {n:Nat} (hn:cleanOdd n) : cleanCyclic n ↔ ∃ p k:Nat,znatPrime p ∧ cleanOdd p ∧ n=Nat.pow p k := oddIff cert hn
end Peanlib.OddClassExact
#print axioms Peanlib.OddClassExact.cert
#print axioms Peanlib.OddClassExact.exactSource
''')
fresh=(old/'PrimePowerCyclicFresh.lean').read_text().replace('import PrimePowerCyclicExact','import OddClassExact').replace('ZMod.isCyclic_units_of_prime_pow','ZMod.isCyclic_units_iff_of_odd').replace('Peanlib.PrimePowerCyclicExact.oddPowerExact','Peanlib.OddClassExact.exactSource').replace('Peanlib.PrimePowerIsoFormal.exportedNegative','Peanlib.OddClassIsoFormal.exportedNegative')
lines=fresh.splitlines()
for i,line in enumerate(lines):
 if 'then components :=' in line:lines[i]=line.replace(' then components :=',' || n == `Peanlib.OddClassIsoFormal.fullDerivation'+''.join(' || n == `'+mapping[m]+'.paProof' for m in mods.values())+' then components :=')
 if 'components.size ==' in line:lines[i]='  unless components.size == 41 do throwError "missing actual formal component PA derivation"'
write(out/'OddClassFresh.lean','\n'.join(lines)+'\n')
print('Structure rows',len(nodes),'new canonical components',len(keys))
