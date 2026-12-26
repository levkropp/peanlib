import pathlib,json,hashlib,re,sys
W=pathlib.Path('.work');D=W/'pell-generator-formal'
M={
 'product':(W/'pell-general-product-checked','Replay',[],None),
 'normmul':(W/'pell-general-normmul-checked','PellPowerNormLinked',[],None),
 'zero':(W/'pell-power-part-zero-checked','PellPowerZeroLinked',[],None),
 'peel':(W/'pell-power-part-peel-checked','PellPowerPeelLinked',[],None),
 'betaappend':(W/'pell-power-part-betaappend-checked','PellPowerBetaAppendLinked',[],None),
 'traceextend':(W/'pell-power-trace-legacy-checked','PellPowerTraceExtendLinked',['betaappend'],'PellPowerTraceExtendFormal'),
 'extend':(W/'pell-power-part-extend-checked','PellPowerExtendLinked',['traceextend'],'PellPowerExtendFormal'),
 'base0':(W/'pell-power-part-base0-checked','PellPowerBaseLinked',['zero','peel','extend'],'PellPowerBaseFormal'),
 'total':(W/'pell-power-part-total-checked','PellPowerTotalLinked',['base0'],'PellPowerTotalFormal'),
 'unique':(W/'pell-power-part-unique-checked','PellPowerUniqueLinked',['base0'],'PellPowerUniqueFormal'),
 'succ':(W/'pell-power-part-succ-checked','PellPowerSuccLinked',['base0','unique'],'PellPowerSuccFormal'),
 'graph':(W/'pell-power-part-graph-input','PellPowerGraphLinked',['base0','total','unique','succ'],'PellPowerGraphFormal'),
 'inv':(W/'pell-power-part-inv-checked','PellPowerInvariantLinked',['normmul','graph'],'PellPowerInvariantFormal'),
 'x':(W/'pell-power-part-x-checked','PellPowerXLinked',['graph','inv','product'],'PellPowerXFormal'),
 'y':(W/'pell-power-part-y-checked','PellPowerYLinked',['graph','inv','x','product'],'PellPowerYFormal'),
 'final':(W/'pell-power-part-final-checked','PellPowerTerminalLinked',['graph','inv','x','y'],'PellPowerFormal'),
 'ibasic':(W/'pell-fundamental-inverse-basic-checked','PellFundInverseBasicReplay',[],None),
 'iorder':(W/'pell-fundamental-inverse-order-checked','PellFundInverseOrderReplay',[],None),
 'dcancel':(W/'pell-fundamental-descent-cancel-checked','PellFundDescCancelLinked',[],None),
 'dnorm':(W/'pell-fundamental-descent-norm-checked','PellFundDescNormLinked',['normmul'],'PellFundDescNormFormal'),
 'dlt':(W/'pell-fundamental-descent-lt-checked','PellFundDescLtLinked',['iorder'],'PellFundDescLtFormal'),
 'dforward':(W/'pell-fundamental-descent-forward-checked','PellFundDescForwardLinked',['dcancel'],'PellFundDescForwardFormal'),
 'dstep':(W/'pell-fundamental-descent-step-checked','PellFundDescStepLinked',['ibasic','iorder','dnorm','dlt','dforward'],'PellFundDescStepFormal'),
 'gbase':(W/'pell-fundamental-generation-part-base-checked','PellFundGenerationBaseLinked',[],None),
 'gadvance':(W/'pell-fundamental-generation-part-advance-checked','PellFundGenerationAdvanceLinked',['dstep','graph'],'PellFundGenerationAdvanceFormal'),
 'gstep':(W/'pell-fundamental-generation-part-step-checked','PellFundGenerationStepLinked',['gbase','gadvance'],'PellFundGenerationStepFormal'),
 'generation':(W/'pell-fundamental-generation-part-final-checked','PellFundGenerationLinked',['gstep'],'PellFundGenerationFormal'),
 'complete':(W/'pell-fundamental-generation-bundle-checked','PellFundGenerationCompleteLinked',['final','generation'],'PellFundGenerationCompleteFormal'),
 'variant':(W/'pell-positive-variant-checked','PellPositiveVariantReplay',[],None),
 'signed':(W/'pell-full-signed-generation-signed-checked','PellFullSignedGenerationLinked',['generation','variant'],'PellFullSignedGenerationFormal'),
 'scomplete':(W/'pell-full-signed-generation-bundle-checked','PellFullSignedGenerationCompleteLinked',['final','signed'],'PellFullSignedGenerationCompleteFormal')}

M['zx']=(W/'pell-zpower-part-zx-checked','PellZPowerXLinked',['graph','x'],'PellZPowerXFormal')
M['mnonneg']=(W/'pell-fundamental-monotonic-nonneg-checked','PellFundMonotonicNatNonnegLinked',['graph','y'],'PellFundMonotonicNatNonnegFormal')
M['fundorder']=(W/'pell-fundamental-order-checked','PellGeneratorFundOrderLinked',[],None)
oldlocal={}
exec((W/'render-pell-minimum-dag.py').read_text().split('def sha(p):')[0],oldlocal)
for k,(path,mod,deps,formal) in oldlocal['M'].items():
 if k=='basebundle':continue
 name='a'+k
 if k=='dduplicate':mod='PellApproxDduplicateLinked'
 M[name]=(path,mod,['a'+q for q in deps],formal)
# The earlier minimum theorem was the terminal of that source-only DAG.
group='pell-generator-'
for key,deps in {
 'step':['graph','inv','x','mnonneg'],'power':['gstepbound','graph'],'zbound':['gpower','graph'],'min':['gzbound','zx'],'fund':['gmin'],
 'posz':[],'negz':['graph'],'gen':['signed','gposz','gnegz'],'uniq':['gfund','fundorder'],
 'natfund':['amnonzero'],'exist':['amfinal','gnatfund','ggen','guniq']
}.items():
 k='gstepbound' if key=='step' else 'g'+key
 module='PellGenerator'+key[0].upper()+key[1:]+'Linked'
 form='PellGenerator'+key[0].upper()+key[1:]+'Formal' if deps else None
 M[k]=(W/(group+key+'-checked'),module,deps,form)
M['gnegz']=(W/'pell-generator-negz-legacy-checked','PellGeneratorNegzLinked',['graph'],'PellGeneratorNegzFormal')
M['terminal']=(W/'pell-generator-bundle-checked','PellGeneratorTerminalLinked',['aterminal','scomplete','gfund','ggen','guniq','gexist'],'PellGeneratorFormal')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
targets={}
def target(k):
 if k in targets:return targets[k]
 d,m,deps,f=M[k];e=json.loads((d/'evidence.json').read_text())
 assert len(e['zeroAxiomDeclarations'])==6
 if k in ['traceextend','gbase','actable','gnegz']:assert e['peanis']=='eeb77c79c5cb80abfa709301af9cc02f0c346081' and 'receiptSchema' not in e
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
 for d in M[k][2]:visit(d)
 seen.add(k);order.append(k)
anchor=(M['product'][0]/'Replay.lean').read_text();pre=anchor[:anchor.index('namespace Replay')]
for k in sys.argv[1:]:visit(k)
for k in order:
 d,m,deps,f=M[k];tar=target(k);r=(d/'Replay.lean').read_text();i=r.index('namespace Replay');own=r[:i]
 if k in ['traceextend','gbase','actable']:
  assert hashlib.sha256(own.encode()).hexdigest()=='515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'
  def core(a):return a[a.index('/- Two independent de Bruijn indices.'):a.index('end Peanis.Export\n')+len('end Peanis.Export\n')]
  assert core(own)==core(pre) and hashlib.sha256(core(pre).encode()).hexdigest()=='b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e'
  suffix=own[own.index('end Peanis.Export\n')+len('end Peanis.Export\n'):]
  assert hashlib.sha256(suffix.encode()).hexdigest()=='760402b1f7411caef8176c7314ab80e9ada4f74b1b2f25fc5456223512c1f186'
  official=pathlib.Path('../peanis-pinned/Peanis/Replay.lean');assert sha(official)=='03e3379c04b0ab1b14dbce6705eb627713b33499bd933fdcf3072075b5b3eb21'
  assert suffix.strip()==official.read_text().removeprefix('import Peanis.Kernel\n').strip()
  (D/'OfficialPinnedReplayBlock.lean').write_bytes(official.read_bytes())
  (D/'LegacyBlockSupport.lean').write_text('import Replay\n\n'+suffix+''.join('#print axioms Peanis.ReplayBlock.'+n+'\n' for n in ['exactness','link','finish']))
 elif k=='gnegz':
  assert hashlib.sha256(own.encode()).hexdigest()=='41d63c8a5983667fa4ac313f08ca7589d32233af054705ffc0f8b1d09dcb583f'
  def core(a):return a[a.index('/- Two independent de Bruijn indices.'):a.index('end Peanis.Export\n')+len('end Peanis.Export\n')]
  assert core(own)==core(pre) and hashlib.sha256(core(pre).encode()).hexdigest()=='b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e'
 else:assert own==pre,(k,'prelude')
 l=r if m=='Replay' else 'import Replay\n'+('import LegacyBlockSupport\n' if k in ['traceextend','gbase','actable'] else '')+'\n'+re.sub(r'\bReplay\b',m,r[i:])
 p=D/(m+'.lean')
 if p.exists():assert p.read_text()==l
 else:p.write_text(l)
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
  if p.exists():assert p.read_text()==text
  else:p.write_text(text)
 print(k,sha(d/'task.json'),'target',hashlib.sha256(json.dumps(tar,separators=(',',':')).encode()).hexdigest())
(D/'pell-generator-dag-plan.json').write_text(json.dumps({k:{'path':str(M[k][0]),'module':M[k][1],'deps':M[k][2],'formal':M[k][3]} for k in order},indent=2)+'\n')
