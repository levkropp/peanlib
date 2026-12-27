import pathlib,json,hashlib,re,sys
W=pathlib.Path('.work');D=W/'faulhaber-formal';D.mkdir(exist_ok=True)
P=json.loads((W/'faulhaber-auto-plan.json').read_text()); Q=json.loads((W/'faulhaber-positive-auto-plan.json').read_text())
if (W/'faulhaber-signed-overrides.json').exists():P.update(json.loads((W/'faulhaber-signed-overrides.json').read_text()))
if (W/'faulhaber-signed-sum-plan.json').exists():P.update({k:v for k,v in json.loads((W/'faulhaber-signed-sum-plan.json').read_text()).items() if k!='faulhaber_complete_signed_sum'})
if (W/'faulhaber-bernoulli-spec-plan.json').exists():P.update({k:v for k,v in json.loads((W/'faulhaber-bernoulli-spec-plan.json').read_text()).items() if not k.startswith('faulhaber_complete_spec_')})
if (W/'faulhaber-spec-choose-plan.json').exists():P.update({k:v for k,v in json.loads((W/'faulhaber-spec-choose-plan.json').read_text()).items() if k=='nat_choose_symm_of_eq_add'})
if (W/'faulhaber-odd-convention-final-plan.json').exists():P.update({k:v for k,v in json.loads((W/'faulhaber-odd-convention-final-plan.json').read_text()).items() if k not in P and k not in Q})
if (W/'faulhaber-double-sign-final-plan.json').exists():P.update({k:v for k,v in json.loads((W/'faulhaber-double-sign-final-plan.json').read_text()).items() if k not in P and k not in Q})
if (W/'faulhaber-fixed-combined-checked-plan.json').exists():P.update({k:v for k,v in json.loads((W/'faulhaber-fixed-combined-checked-plan.json').read_text()).items() if k not in P and k not in Q})
B=json.loads((W/'bernoulli-formal/bernoulli-dag-plan.json').read_text())
I=json.loads((W/'bernoulli-release/survey/checked-bernoulli-graph-convolution-cohort/component-index.json').read_text())
M={}; LEGACY=[]; missing=[]
priorByTask={v['task_sha256']:(k,v['proof_sha256']) for k,v in I.items()}
alias={k:'bern_'+priorByTask[v['taskSha256']][0] for k,v in {**P,**Q}.items() if v['taskSha256'] in priorByTask and priorByTask[v['taskSha256']][1]==v['proofSha256']}
alias['bernoulli_choose_adjacent']='bern_adjacent'
for k,v in B.items():
 M['bern_'+k]=(pathlib.Path(v['path']),v['module'],['bern_'+d for d in v['deps']],v['formal'])
 if k in ['coeffTotal','trace','ready']:LEGACY.append('bern_'+k)
for k,v in {**P,**Q}.items():
 if k in alias:continue
 if k in P and k in Q:assert P[k]['proofSha256']==Q[k]['proofSha256'],k
 d=pathlib.Path(v['dir']) if v['actual'] else W/'faulhaber-auto-checked'/k
 if not (d/'evidence.json').exists():missing.append(k);continue
 e=json.loads((d/'evidence.json').read_text())
 assert e['sha256']['task']==v['taskSha256'] and e['sha256']['proof']==v['proofSha256'],k
 name='Faul'+''.join(x.title() for x in k.removeprefix('faulhaber_').split('_'))
 M[k]=(d,name+'Linked',[alias.get(dep,dep) for dep in v['deps']],name+'Formal' if v['deps'] else None)
 if e['peanis']=='eeb77c79c5cb80abfa709301af9cc02f0c346081':LEGACY.append(k)
for k,t in [('faulhaber_complete_signed','faulhaber_full'),('faulhaber_complete_positive','faulhaber_positive_full'),('faulhaber_complete_signed_sum','faulhaber_signed_sum_full'),('faulhaber_complete_spec_positive','faulhaber_spec_positive_graph'),('faulhaber_complete_spec_signed','faulhaber_spec_signed_graph')]:
 d=W/'faulhaber-auto-checked'/k
 if not (d/'evidence.json').exists():missing.append(k);continue
 name='FaulCompleteSpecPositive' if k=='faulhaber_complete_spec_positive' else 'FaulCompleteSpecSigned' if k=='faulhaber_complete_spec_signed' else 'FaulCompleteSignedSum' if k.endswith('signed_sum') else 'FaulCompleteSigned' if k.endswith('signed') else 'FaulCompletePositive'
 M[k]=(d,name+'Linked',['bern_final',t],name+'Formal')
 e=json.loads((d/'evidence.json').read_text())
 if e['peanis']=='eeb77c79c5cb80abfa709301af9cc02f0c346081':LEGACY.append(k)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
targets={}
def target(k):
 if k in targets:return targets[k]
 d,m,deps,f=M[k];e=json.loads((d/'evidence.json').read_text())
 assert len(e['zeroAxiomDeclarations'])==6
 if k in LEGACY:assert e['peanis']=='eeb77c79c5cb80abfa709301af9cc02f0c346081' and 'receiptSchema' not in e
 else:assert e['peanis']=='0635186e36a48abecdb8b6631ecef31db10b353a' and e['receiptSchema']=='peanis/checked-pa/v1'
 for x,file in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:assert sha(d/file)==e['sha256'][x]
 x=json.loads((d/'task.json').read_text())[1]
 for dep in deps:
  assert x[0]=='imp' and x[1]==target(dep),(k,dep,'exact antecedent mismatch')
  x=x[2]
 targets[k]=x;return x
def formula(k):
 _,m,_,f=M[k];return ('Peanlib.'+f+'.fullTarget') if f else m+'.target'
def deriv(k):
 _,m,_,f=M[k];return ('Peanlib.'+f+'.fullDerivation') if f else m+'.paProof.2.2'
def first(k):
 _,m,_,f=M[k];return ('Peanlib.'+f+'.fullPA.2.1') if f else m+'.paProof.2.1'
def chain(forms,tail):
 for a in reversed(forms):tail='(.imp '+a+' '+tail+')'
 return tail
def render_table(target):
 rows=[];seen={}
 def node(*a):
  if a not in seen:seen[a]=len(rows);rows.append(' '.join(map(str,a)))
  return seen[a]
 def tm(t):
  if isinstance(t,int):
   x=node('z')
   for _ in range(t):x=node('s',x)
   return x
  op,*v=t
  if op=='v':return node('v','n'+str(v[0]))
  if op=='s':return node('s',tm(v[0]))
  if op in ('+','*'):return node(op,tm(v[0]),tm(v[1]))
  if op=='pair':
   x=tm(v[0]);y=tm(v[1]);u=node('+',x,y);return node('+',node('*',u,u),x)
  raise ValueError(t)
 def shift(t):
  if isinstance(t,int):return t
  if t[0]=='v':return ['v',t[1]+1]
  return [t[0],*(shift(x) for x in t[1:])]
 def fm(f):
  if f=='bot':return node('bot')
  op,*v=f
  if op=='=':return node('=',tm(v[0]),tm(v[1]))
  if op=='imp':return node('imp',fm(v[0]),fm(v[1]))
  if op=='all':return node('all',fm(v[0]))
  if op=='not':return fm(['imp',v[0],'bot'])
  if op=='and':return fm(['not',['imp',v[0],['not',v[1]]]])
  if op=='ex':return fm(['not',['all',['not',v[0]]]])
  if op in ('lt','le'):return fm(['ex',['=',['+',['s',shift(v[0])] if op=='lt' else shift(v[0]),['v',0]],shift(v[1])]])
  raise ValueError(f)
 assert fm(target)==len(rows)-1
 return '\n'.join(rows)
order=[];seen=set()
def visit(k):
 if k in seen:return
 if k not in M:raise ValueError('Missing actual official receipt: '+k)
 for d in M[k][2]:visit(d)
 seen.add(k);order.append(k)
anchor=(M['bern_coeffUnique'][0]/'Replay.lean').read_text();pre=anchor[:anchor.index('namespace Replay')]
for k in sys.argv[1:]:visit(alias.get(k,k))
for k in order:
 if k.startswith('bern_'):continue
 d,m,deps,f=M[k];tar=target(k);r=(d/'Replay.lean').read_text();i=r.index('namespace Replay');own=r[:i]
 block=(hashlib.sha256(own.encode()).hexdigest()=='515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19')
 if block:
  assert k in LEGACY
  assert hashlib.sha256(own.encode()).hexdigest()=='515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'
  def core(a):return a[a.index('/- Two independent de Bruijn indices.'):a.index('end Peanis.Export\n')+len('end Peanis.Export\n')]
  assert core(own)==core(pre) and hashlib.sha256(core(pre).encode()).hexdigest()=='b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e'
  suffix=own[own.index('end Peanis.Export\n')+len('end Peanis.Export\n'):]
  assert hashlib.sha256(suffix.encode()).hexdigest()=='760402b1f7411caef8176c7314ab80e9ada4f74b1b2f25fc5456223512c1f186'
  official=pathlib.Path('../peanis-pinned/Peanis/Replay.lean');assert sha(official)=='03e3379c04b0ab1b14dbce6705eb627713b33499bd933fdcf3072075b5b3eb21'
  assert suffix.strip()==official.read_text().removeprefix('import Peanis.Kernel\n').strip()
  (D/'OfficialPinnedReplayBlock.lean').write_bytes(official.read_bytes())
  (D/'LegacyBlockSupport.lean').write_text('import Replay\n\n'+suffix+''.join('#print axioms Peanis.ReplayBlock.'+n+'\n' for n in ['exactness','link','finish']))
 elif hashlib.sha256(own.encode()).hexdigest()=='41d63c8a5983667fa4ac313f08ca7589d32233af054705ffc0f8b1d09dcb583f':
  assert hashlib.sha256(own.encode()).hexdigest()=='41d63c8a5983667fa4ac313f08ca7589d32233af054705ffc0f8b1d09dcb583f'
  def core(a):return a[a.index('/- Two independent de Bruijn indices.'):a.index('end Peanis.Export\n')+len('end Peanis.Export\n')]
  assert core(own)==core(pre) and hashlib.sha256(core(pre).encode()).hexdigest()=='b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e'
 else:assert own==pre,(k,'prelude')
 l=r if m=='Replay' else 'import Replay\n'+('import LegacyBlockSupport\n' if block else '')+'\n'+re.sub(r'\bReplay\b',m,r[i:])
 p=D/(m+'.lean')
 if p.exists() and p.read_text()!=l:
  assert not p.with_suffix('.olean').exists(),(p,'compiled source mismatch');p.write_text(l)
 elif not p.exists():p.write_text(l)
 if f:
  ns='Peanlib.'+f;prefix='\n'.join('import '+z for z in dict.fromkeys(['Replay',m]+[M[x][3] or M[x][1] for x in deps]))
  tail=m+'.target'
  for _ in deps:tail='implicationTail ('+tail+')'
  form=chain([formula(x) for x in deps],'fullTarget')
  body=f'  have h0 : Derives .pa [] {form} := terminalExact ▸ {m}.paProof.2.2\n'
  for i,x in enumerate(deps):body+=f'  have h{i+1} := Derives.app (m := .pa) (a := {formula(x)})\n    {first(x)} h{i} {deriv(x)}\n'
  body+=f'  exact h{len(deps)}'
  text=prefix+f'''
namespace {ns}
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := {tail}
def expectedFullTarget : Form :=
  peanis_table% "{render_table(tar)}"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : {m}.target = {form} := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
{body}
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end {ns}
#print axioms {ns}.fullTargetExact
#print axioms {ns}.fullDerivation
#print axioms {ns}.fullPA
#print axioms {ns}.exportedNegative
'''
  p=D/(f+'.lean')
  if p.exists() and p.read_text()!=text:
   assert not p.with_suffix('.olean').exists(),(p,'compiled source mismatch');p.write_text(text)
  elif not p.exists():p.write_text(text)
 print(k,sha(d/'task.json'),'target',hashlib.sha256(json.dumps(tar,separators=(',',':')).encode()).hexdigest())
(D/'faulhaber-dag-plan.json').write_text(json.dumps({k:{'path':str(M[k][0]),'module':M[k][1],'deps':M[k][2],'formal':M[k][3]} for k in order},indent=2)+'\n')
