from pathlib import Path
import re,json,hashlib,sys
base=Path('.work');old=base/'prime-cyclic-split-exact';out=base/'prime-power-split-exact';out.mkdir(exist_ok=True)
anchor=(old/'Replay.lean').read_text();prelude=anchor.split('namespace Replay',1)[0]
keys=['unique','pascal','choose','term','prefix','power','lift','order','rankmono','rankbound','rankinj','rankorder','rankfinite','rank','totientprime','countdvd','countmultiple','totientval','ordnosmall','cpower','totient','terminal']
deps={
 'unique':[],'pascal':['unique'],'choose':['pascal','unique'],'term':['choose'],'prefix':['term'],'power':['prefix'],'lift':['power'],'order':['lift','orders'],'rankmono':[],'rankbound':['rankmono'],'rankinj':['rankmono'],'rankorder':[],'rankfinite':[],'rank':['rankbound','rankinj','rankorder','rankfinite'],'totientprime':[],'countdvd':[],'countmultiple':[],'totientval':['totientprime','countdvd','countmultiple'],'ordnosmall':[],'cpower':[],'totient':['primitive','euler','order','orders','totientval','ordnosmall','cpower'],'terminal':['totient','rank','totientval','cpower']}
modules={k:'PrimePowerLinked_'+k for k in keys}
prior={'primitive':json.loads((old/'original-full-target.json').read_text()),'euler':json.loads((base/'euler-period-checked'/'task.json').read_text())[1],'orders':json.loads((base/'prime-cyclic-orders-checked'/'task.json').read_text())[1]}
CORE_START='/- Two independent de Bruijn indices.';CORE_END='end Peanis.Export\n'
sha=lambda x:hashlib.sha256(x.encode()).hexdigest()
PRELUDES={'327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15':'checked','515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19':'legacy-block','41d63c8a5983667fa4ac313f08ca7589d32233af054705ffc0f8b1d09dcb583f':'legacy-plain'}
CORE_SHA='b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e';TAIL_SHA='760402b1f7411caef8176c7314ab80e9ada4f74b1b2f25fc5456223512c1f186';OFFICIAL_SHA='03e3379c04b0ab1b14dbce6705eb627713b33499bd933fdcf3072075b5b3eb21'
def splitpre(pre):
 cs,ce=pre.index(CORE_START),pre.index(CORE_END)+len(CORE_END);core=pre[cs:ce];assert sha(core)==CORE_SHA;return core,pre[ce:]
anchorcore,_=splitpre(prelude);assert sha(prelude) in PRELUDES
rootpath='survey/checked-odd-prime-power-cyclic-cohort/evidence'
oldmaps=json.loads((old/'namespace-isolation.json').read_text())['substitution']
mapping={**oldmaps,**{m:'PrimePowerIso'+m for m in modules.values()},'PrimePowerCyclicFormal':'PrimePowerIsoFormal','LegacyBlockSupport':'PrimePowerIsoLegacyBlockSupport'}
pat=re.compile(r'\b(?:'+'|'.join(sorted(mapping,key=len,reverse=True))+r')\b')
def exactWrite(p,s):
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
def isolate(m):
 raw=(out/(m+'.lean')).read_text();exactWrite(out/(mapping[m]+'.lean'),pat.sub(lambda x:mapping[x.group(0)],raw))
targets=dict(prior);srcs={};legacy_key=None;legacy_tail=None;proofs={'primitive':'Peanlib.PrimitiveRootFormal.fullDerivation','euler':'PrimitiveEulerLinked.paProof.2.2','orders':'PrimitiveOrdersLinked.paProof.2.2'}
for key in keys:
 d=base/'prime-power-split-inputs';raw=json.loads((d/(key+'.task.json')).read_text())[1]
 f=raw
 for p in deps[key]:
  assert f[0]=='imp' and f[1]==targets[p],(key,p)
  f=f[2]
 targets[key]=f
 if not deps[key]:proofs[key]=modules[key]+'.paProof.2.2'
 else:proofs[key]='derive_'+key
 actual=base/('prime-power-split-'+key+'-checked');rp=actual/'Replay.lean'
 if not rp.exists():continue
 assert json.loads((actual/'task.json').read_text())[1]==raw,key
 s=rp.read_text();pre,body=s.split('namespace Replay',1);kind=PRELUDES[sha(pre)];core,tail=splitpre(pre);assert core==anchorcore,key
 if kind=='legacy-block':
  assert sha(tail)==TAIL_SHA
  if legacy_tail is None:legacy_key=key;legacy_tail=tail
  else:assert legacy_tail==tail
 linked='import Replay\n'+('import LegacyBlockSupport\n' if kind=='legacy-block' else '')+'\n'+re.sub(r'\bReplay\b',modules[key],'namespace Replay'+body)
 exactWrite(out/(modules[key]+'.lean'),linked);isolate(modules[key]);srcs[key]=s
full=targets['terminal'];original=json.loads((base/'prime-power-cyclic-bounded-v2-draft.json').read_text())[1];assert full==original
(out/'original-full-target.json').write_text(json.dumps(full,separators=(',',':'))+'\n')
if legacy_tail is not None:
 official=Path('../peanis-pinned/Peanis/Replay.lean').read_text();assert sha(official)==OFFICIAL_SHA and official.startswith('import Peanis.Kernel\n');assert legacy_tail.strip()==official[len('import Peanis.Kernel\n'):].strip()
 (out/'LegacyBlockPinned.lean.txt').write_text(official)
 block_names=['Peanis.ReplayBlock.exactness','Peanis.ReplayBlock.link','Peanis.ReplayBlock.finish']
 helper='import Replay\n\n'+legacy_tail+''.join('#print axioms '+n+'\n' for n in block_names)
 exactWrite(out/'LegacyBlockSupport.lean',helper);isolate('LegacyBlockSupport')
 expected_audit=''.join("'"+n+"' does not depend on any axioms\n" for n in block_names)
 meta={'kind':'stock-core-v1','coreSha256':CORE_SHA,'legacyBlock':{'sourceKey':legacy_key,'path':rootpath+'/LegacyBlockSupport.lean','sha256':sha(helper),'pinned_source_path':rootpath+'/LegacyBlockPinned.lean.txt','pinned_source_sha256':OFFICIAL_SHA,'audit_report_path':rootpath+'/LegacyBlockSupport.log','audit_report_sha256':sha(expected_audit)}}
 (out/'composition-prelude.json').write_text(json.dumps(meta,indent=2)+'\n')
if len(srcs)<len(keys):
 print('Actual checked components available',list(srcs),'missing',[k for k in keys if k not in srcs]);sys.exit(0)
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
typ=srcs['terminal'].split('theorem exportedNegative :',1)[1].split(' :=\n',1)[0].strip()
for _ in deps['terminal']:typ=implBody(typ)
header='import PrimitiveRootFormal\n'+''.join('import '+modules[k]+'\n' for k in keys)+'''namespace Peanlib.PrimePowerCyclicFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
open Peanlib.PrimitiveRootFormal (dropPremises)
'''
defs=[];theorems=[]
for k in keys:
 if not deps[k]:continue
 f='fullTarget' if k=='terminal' else 'target_'+k
 t='fullDerivation' if k=='terminal' else proofs[k]
 defs.append(f'def {f} : Form := dropPremises {len(deps[k])} {modules[k]}.target')
 d=modules[k]+'.paProof.2.2'
 for p in deps[k]:d=f'(Derives.app rfl {d} {proofs[p]})'
 theorems.append(f'theorem {t} : Derives .pa [] {f} := {d}')
body='\n'.join(defs)+'\ndef expectedFullTarget : Form := peanis_table% "'+'\n'.join(nodes)+'"\ntheorem fullTargetExact : fullTarget = expectedFullTarget := rfl\n'+'\n'.join(theorems)+'\n'
body+='theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩\n'
body+='theorem exportedNegative : '+typ+' := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))\nend\nend Peanlib.PrimePowerCyclicFormal\n'
names=['fullTargetExact']+[('fullDerivation' if k=='terminal' else proofs[k]) for k in keys if deps[k]]+['fullPA','exportedNegative']
body+=''.join('#print axioms Peanlib.PrimePowerCyclicFormal.'+n+'\n' for n in names)
(out/'PrimePowerCyclicFormal.lean').write_text(header+body)
print('Full target structure rows',len(nodes),'proof components',len(keys))
# Separate deterministic namespace copy shares the previous primitive V3 qualified anchor
isolate('PrimePowerCyclicFormal')
print('Namespace copy generated')
