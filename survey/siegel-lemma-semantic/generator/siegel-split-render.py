"""Reproduce the exact mixed-stock Peanis formal Derives DAG. No proof credit until Lean rechecks every linked receipt and final theorem."""
from pathlib import Path
import argparse, hashlib, json, re, shutil

def sha(b): return hashlib.sha256(b).hexdigest()
def read_json(p): return json.loads(p.read_bytes())
def dump(p,obj): p.write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n', encoding='utf-8',newline='\n')
CORE_START=b'/- Two independent de Bruijn indices.'
CORE_END=b'end Peanis.Export\n'
CORE_SHA='b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e'
PRELUDES={
 '327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15':'checked',
 '515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19':'legacy-block',
 '41d63c8a5983667fa4ac313f08ca7589d32233af054705ffc0f8b1d09dcb583f':'legacy-plain'}
LEGACY_TAIL_SHA='760402b1f7411caef8176c7314ab80e9ada4f74b1b2f25fc5456223512c1f186'
keys={}; modules={}
anchor='append'
class Rows:
 def __init__(self):self.rows=[];self.index={}
 def row(self,op,*args):
  r=(op,*args)
  if r not in self.index:self.index[r]=len(self.rows);self.rows.append(r)
  return self.index[r]
 def shift(self,t):
  if isinstance(t,int):return t
  if t[0]=='v':return ['v',t[1]+1]
  return [t[0],*[self.shift(x) for x in t[1:]]]
 def tm(self,t):
  if isinstance(t,int):
   assert 0<=t<=255
   p=self.row('z')
   for _ in range(t):p=self.row('s',p)
   return p
  op,*args=t
  if op=='v':return self.row('v','n'+str(args[0]))
  if op=='s':return self.row(op,self.tm(args[0]))
  if op=='pair':
   x,y=map(self.tm,args);total=self.row('+',x,y);return self.row('+',self.row('*',total,total),x)
  assert op in ('+','*')
  return self.row(op,*map(self.tm,args))
 def fm(self,f):
  if f=='bot':return self.row('bot')
  op,*args=f
  if op=='=':return self.row('=',*map(self.tm,args))
  if op=='imp':return self.row('imp',*map(self.fm,args))
  if op=='all':return self.row('all',self.fm(args[0]))
  if op=='not':return self.fm(['imp',args[0],'bot'])
  if op=='and':return self.fm(['not',['imp',args[0],['not',args[1]]]])
  if op=='iff':return self.fm(['and',['imp',args[0],args[1]],['imp',args[1],args[0]]])
  if op=='ex':return self.fm(['not',['all',['not',args[0]]]])
  if op in ('le','lt'):
   lhs,rhs=map(self.shift,args)
   return self.fm(['ex',['=',['+',['s',lhs] if op=='lt' else lhs,['v',0]],rhs]])
  raise Exception('unsupported formula '+op)
 def table(self,f):
  root=self.fm(f);assert root==len(self.rows)-1
  return '\n'.join(' '.join(map(str,r)) for r in self.rows)

BLOCK_NAMES=['Peanis.ReplayBlock.exactness','Peanis.ReplayBlock.link','Peanis.ReplayBlock.finish']
OFFICIAL_SHA='03e3379c04b0ab1b14dbce6705eb627713b33499bd933fdcf3072075b5b3eb21'
def prep(prior,src,manifest,out,rootpath,expected_full,official_helper):
 global keys,modules
 m=read_json(manifest)
 keys={k:[] for k in m['external']}
 keys.update({k:r['cuts'] for k,r in m['components'].items()})
 reachable=set()
 def visit(k):
  if k in reachable:return
  reachable.add(k)
  for dep in keys[k]:visit(dep)
 visit('terminal')
 keys={k:ds for k,ds in keys.items() if k in reachable}
 modules={k:'Siegel'+k.capitalize() for k in keys};modules[anchor]='Replay' 
 out.mkdir(parents=True,exist_ok=True)
 core=None;legacy_tail=None;legacy_key=None;index={};replay_text={};tail_kind={}
 for k,deps in keys.items():
  source=prior/m['external'][k]['id'] if k in m['external'] else src/k
  target=out/k
  target.mkdir(exist_ok=True)
  for fn in ['task.json','proof.json','Replay.lean','evidence.json']:
   shutil.copyfile(source/fn,target/fn)
  task=read_json(target/'task.json');proof=read_json(target/'proof.json');ev=read_json(target/'evidence.json')
  assert task[:2]==proof[:2] and task[0]=='pa'
  hs={name:sha((target/fn).read_bytes()) for name,fn in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]}
  assert all(ev['sha256'][k]==v for k,v in hs.items())
  raw=(target/'Replay.lean').read_bytes();off=raw.index(b'namespace Replay');prelude=raw[:off]
  kind=PRELUDES[sha(prelude)];tail_kind[k]=kind
  cs,ce=prelude.index(CORE_START),prelude.index(CORE_END)+len(CORE_END)
  shared=prelude[cs:ce];assert sha(shared)==CORE_SHA
  if core is None:core=shared
  else:assert core==shared
  if kind=='legacy-block':
   tail=prelude[ce:];assert sha(tail)==LEGACY_TAIL_SHA
   if legacy_tail is None:legacy_tail=tail;legacy_key=k
   else:assert legacy_tail==tail
  replay_text[k]=raw[off:]
  f=task[1];goal=f
  for d in deps:
   assert goal[0]=='imp' and goal[1]==index[d]['dischargedFormula'],f'{k}: exact PA antecedent {d} mismatch'
   goal=goal[2]
  path=lambda name:f'{rootpath}/{k}/{name}'
  idx={'task_path':path('task.json'),'proof_path':path('proof.json'),'replay_path':path('Replay.lean'),'evidence_path':path('evidence.json'),
       'task_sha256':hs['task'],'proof_sha256':hs['proof'],'replay_sha256':hs['replay'],'checkerRevision':ev['peanis'],'receiptSchema':ev.get('receiptSchema'),
       'zero_axiom_declarations':ev['zeroAxiomDeclarations'],'dependencyKeys':deps,'leadingUniversalsBeforePremises':0,'conditionalFormula':f,'dischargedFormula':goal,
       'sharedPreludeSha256':sha(prelude),'sharedCoreSha256':CORE_SHA,'receiptPreludeSha256':sha(prelude)}
  if 'producerCommand' in ev['verification']:idx['producerCommand']=ev['verification']['producerCommand']
  # JavaScript validator uses undefined, not null, for historic receipt schema.
  if idx['receiptSchema'] is None:del idx['receiptSchema']
  index[k]=idx
 assert tail_kind[anchor]=='checked'
 assert index['terminal']['dischargedFormula']==read_json(expected_full)[1]
 compositionPrelude=None
 if any(v!='checked' for v in tail_kind.values()):
  assert legacy_key and legacy_tail, 'mixed checked/legacy requires actual legacy-block support'
  official=official_helper.read_bytes()
  assert sha(official)==OFFICIAL_SHA and official.startswith(b'import Peanis.Kernel\n')
  assert legacy_tail.strip()==official[len(b'import Peanis.Kernel\n'):].strip()
  (out/'LegacyBlockPinned.lean.txt').write_bytes(official)
  helper=b'import Replay\n\n'+legacy_tail+('\n'.join('#print axioms '+n for n in BLOCK_NAMES)+'\n').encode()
  (out/'LegacyBlockSupport.lean').write_bytes(helper)
  expected_audit=('\n'.join("'"+n+"' does not depend on any axioms" for n in BLOCK_NAMES)+'\n').encode()
  # This is only the expected digest; no proof log is fabricated. Compile the
  # exact helper using stock Lean, redirect actual stdout to the report file.
  compositionPrelude={'kind':'stock-core-v1','coreSha256':CORE_SHA,'legacyBlock':{'sourceKey':legacy_key,'path':rootpath+'/LegacyBlockSupport.lean','sha256':sha(helper),'pinned_source_path':rootpath+'/LegacyBlockPinned.lean.txt','pinned_source_sha256':OFFICIAL_SHA,'audit_report_path':rootpath+'/LegacyBlockSupport.log','audit_report_sha256':sha(expected_audit)}}

 for k,idx in index.items():
  if k==anchor:linked=out/k/'Replay.lean';path=idx['replay_path']
  else:
   # All renamed original proof commands compile against the exact common
   # Peanis core and the exact matching helper copied from a checked receipt.
   imports=b'import Replay\n'+(b'import LegacyBlockSupport\n' if tail_kind[k]=='legacy-block' else b'')+b'\n'
   body=re.sub(rb'\bReplay\b',modules[k].encode(),replay_text[k])
   linked=out/(modules[k]+'.lean');expected=imports+body
   if linked.exists():assert linked.read_bytes()==expected, f'{k}: previously compiled source changed'
   else:linked.write_bytes(expected)
   path=rootpath+'/'+linked.name
  idx.update(linked_path=path,linked_sha256=sha(linked.read_bytes()))
 dump(out/'component-index.json',index)
 if compositionPrelude is not None:dump(out/'composition-prelude.json',compositionPrelude)
 # Derives.app composes checked PA derivations, not host arithmetic or assertion.
 proof_names={}
 lines=[*['import '+modules[k] for k in keys], 'open Peanis','namespace SiegelFormal','set_option maxHeartbeats 128000000','set_option maxRecDepth 16384','',
 '''noncomputable def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
noncomputable def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n''','']
 for k,deps in keys.items():
  m=modules[k]
  if not deps:proof_names[k]=m+'.paProof.2.2';continue
  label='full' if k=='terminal' else k
  lines.append(f'noncomputable def {label}Target : Form := discharge {len(deps)} {m}.target')
  d=m+'.paProof.2.2'
  for dep in deps:d=f'Derives.app (by rfl) ({d}) ({proof_names[dep]})'
  lines.append(f'theorem {label}Derivation : Derives .pa [] {label}Target :=\n  {d}')
  proof_names[k]=label+'Derivation'
  if k=='terminal':
   rows=Rows().table(index[k]['dischargedFormula'])
   lines.append(f'def expectedFullTarget : Form :=\n  peanis_table% "{rows}"')
   lines.append('theorem fullTargetExact : fullTarget = expectedFullTarget := rfl')
   lines.append('theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=\n  ⟨by decide, by decide, fullDerivation⟩')
   lines.append('theorem exportedNegative : (negative fullTarget).denote emptyEnv :=\n  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h => nomatch h))')
 lines.append('end SiegelFormal')
 for n in [(('full' if k=='terminal' else k)+'Derivation') for k,deps in keys.items() if deps]+['fullTargetExact','fullPA','exportedNegative']:
  lines.append('#print axioms SiegelFormal.'+n)
 (out/'SiegelFormal.lean').write_text('\n'.join(lines)+'\n',encoding='utf-8',newline='\n')
 print('Mixed exact core:',CORE_SHA,'components',len(index),'formal SHA',sha((out/'SiegelFormal.lean').read_bytes()))

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('prior',type=Path);p.add_argument('source',type=Path);p.add_argument('manifest',type=Path);p.add_argument('out',type=Path);p.add_argument('expected_full',type=Path);p.add_argument('--pinned-legacy-helper',type=Path);p.add_argument('--rootpath',default='survey/siegel-lemma-semantic/composed');a=p.parse_args();prep(a.prior,a.source,a.manifest,a.out,a.rootpath,a.expected_full,a.pinned_legacy_helper)
