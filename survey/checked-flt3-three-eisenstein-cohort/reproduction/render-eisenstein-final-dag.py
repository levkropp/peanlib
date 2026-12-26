import pathlib,json,hashlib,re,shutil,sys
ROOT=pathlib.Path('.work')
D=ROOT/'eisenstein-gcd-formal'
def row(path,module,deps=(),formal=None,existing=False):
 return dict(path=path,module=module,deps=list(deps),formal=formal,existing=existing)
M={
 'euclid':row(D/'euclid','Replay',existing=True),
 'norm':row(D/'norm','EisensteinNormLinked',existing=True),
 'gcd':row(D/'terminal','EisensteinGcdLinked',['euclid','norm'],'EisensteinGcdFormal',True),
 'basic':row(D/'coprime','EisensteinCoprimeLinked',existing=True),
 'gcdApps':row(D/'applications','EisensteinGcdAppsLinked',['gcd','basic','norm'],'EisensteinGcdAppsFormal',True),
 'domain':row(D/'domain','EisensteinDomainLinked',existing=True),
 'algebra':row(D/'cubeg-algebra','EisensteinCubeAlgebraLinked',['domain','basic'],'EisensteinCubeAlgebraFormal',True),
 'cubeBase':row(D/'cubeg-base','EisensteinCubeGraphLinked',existing=True),
 'cubeMain':row(D/'cubeg-main','EisensteinCubeMainLinked',['cubeBase','algebra','gcdApps','basic','domain'],'EisensteinCubeMainFormal',True),
 'lambdaPrime':row(ROOT/'eisenstein-lambda-prime-checked','EisensteinLambdaPrimeLinked'),
 'cube9':row(ROOT/'eisenstein-cube-checked','EisensteinCubeNineLinked'),
 'lambda4':row(ROOT/'eisenstein-lambda-four-checked','EisensteinLambdaFourLinked'),
 'lambdaGraph':row(ROOT/'eisenstein-lambda-graph-cond-checked','EisensteinLambdaGraphLinked',['domain','cubeBase','lambdaPrime'],'EisensteinLambdaGraphFormal'),
 'rotation':row(ROOT/'eisenstein-root-direct/eisenstein-rotate-stock-receipt','EisensteinRotationLinked'),
 'factorpair':row(ROOT/'eisenstein-root-direct/eisenstein-factor-pair-stock-receipt','EisensteinFactorPairLinked'),
 'residue':row(ROOT/'eisenstein-root-direct/eisenstein-residue-stock-receipt','EisensteinResidueLinked'),
 'factorization':row(ROOT/'eisenstein-factorization-checked','EisensteinFactorizationLinked'),
 'lambdaFactor':row(ROOT/'eisenstein-lambda-factor-reduce-checked','EisensteinLambdaFactorLinked'),
 'normDescent':row(ROOT/'eisenstein-norm-descent-checked','EisensteinNormDescentLinked'),
 'oldReduction':row(ROOT/'flt3-case2-full-checked','EisensteinOldReductionLinked'),
}
for key in ['rotationSolution','reducedCoprime','reductionBase','reduction','cubeunit','linear','sign','signBase','signSolution','setup','reduce','extractBases','finishExists']:
 tag=key[0].upper()+key[1:]
 inp=next((ROOT/('eisenstein-bundle-'+key+suffix)/'premises.json' for suffix in ['-input-v3','-input-v2','-input'] if (ROOT/('eisenstein-bundle-'+key+suffix)/'premises.json').exists()))
 deps=json.loads(inp.read_text())['premises']
 M[key]=row(ROOT/('eisenstein-bundle-'+key+'-checked'),'Eisenstein'+tag+'Linked',deps,'Eisenstein'+tag+'Formal')
M['step']=row(ROOT/'eisenstein-descent-stepScoped-checked','EisensteinReducedStepLinked',['extractBases','finishExists'],'EisensteinReducedStepFormal')
M['setupReduce']=row(ROOT/'eisenstein-descent-setupReduce-checked','EisensteinSetupReduceLinked',['setup','reduce'],'EisensteinSetupReduceFormal')
M['combine']=row(ROOT/'eisenstein-descent-combineSmall-checked','EisensteinOneStepLinked',['setupReduce','step'],'EisensteinOneStepFormal')
M['induction']=row(ROOT/'eisenstein-descent-induction-stock-receipt','EisensteinInductionLinked',['combine'],'EisensteinInductionFormal')
M['Hbridge']=row(ROOT/'eisenstein-flt3-bridge-stock-receipt','EisensteinHBridgeLinked',['induction'],'EisensteinHBridgeFormal')
M['final']=row(ROOT/'eisenstein-flt3-final-projection-checked','EisensteinFLTThreeLinked',['oldReduction','Hbridge'],'EisensteinFLTThreeFormal')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify_files(node):
 p=node['path']
 e=json.loads((p/'evidence.json').read_text())
 assert e['receiptSchema']=='peanis/checked-pa/v1' and e['peanis']=='0635186e36a48abecdb8b6631ecef31db10b353a'
 assert len(e['zeroAxiomDeclarations'])==6
 for k,f in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:assert sha(p/f)==e['sha256'][k],(p,f)
 return e
targets={}
def target(key):
 if key in targets:return targets[key]
 node=M[key];verify_files(node)
 f=json.loads((node['path']/'task.json').read_text())[1]
 for k in node['deps']:
  assert f[0]=='imp' and f[1]==target(k),(key,k,'exact formula mismatch')
  f=f[2]
 targets[key]=f
 return f
def qualified(k): return ('Peanlib.'+M[k]['formal']+'.fullTarget' if M[k]['formal'] else M[k]['module']+'.target')
def proof(k):return ('Peanlib.'+M[k]['formal']+'.fullDerivation' if M[k]['formal'] else M[k]['module']+'.paProof.2.2')
def fo(k):return ('Peanlib.'+M[k]['formal']+'.fullPA.2.1' if M[k]['formal'] else M[k]['module']+'.paProof.2.1')
def rightchain(forms,tail):
 for a in reversed(forms):tail='(.imp '+a+' '+tail+')'
 return tail
def render_formula(f):
 global target
 # Independent rendering code from previously validated canonical generator.
 old=target;target=f
 src=(ROOT/'render-eisenstein-gcd.py').read_text()
 loc=dict(target=f)
 exec(src[src.index('rows=[]; seen={}'):src.index("formal='''")],loc)
 target=old
 return loc['table']
# use a local independent renderer; name 'target' must not shadow function.
def core_table(f):
 src=(ROOT/'render-eisenstein-gcd.py').read_text()
 env={'target':f}
 exec(src[src.index('rows=[]; seen={}'):src.index("formal='''")],env)
 return env['table']
order=[];seen=set()
def visit(k):
 if k in seen:return
 for d in M[k]['deps']:visit(d)
 seen.add(k);order.append(k)
def render(k):
 node=M[k];f=target(k);p=node['path'];mod=node['module'];formal=node['formal']
 raw=(p/'Replay.lean').read_text();anchor=(D/'euclid'/'Replay.lean').read_text()
 off=raw.index('namespace Replay');assert raw[:off]==anchor[:anchor.index('namespace Replay')],(k,'prelude mismatch')
 if not node['existing']:
  linked='import Replay\n\n'+re.sub(r'\bReplay\b',mod,raw[off:])
  q=D/(mod+'.lean')
  if q.exists():assert q.read_text()==linked
  else:q.write_text(linked)
 if formal and not node['existing']:
  deps=node['deps'];ns='Peanlib.'+formal
  imports=['Replay',mod]+[M[d]['formal'] or M[d]['module'] for d in deps]
  prefix='\n'.join('import '+m for m in dict.fromkeys(imports))
  tail=mod+'.target'
  for _ in deps:tail='implicationTail ('+tail+')'
  form=rightchain([qualified(d) for d in deps],'fullTarget')
  body=f'  have h0 : Derives .pa [] {form} := terminalExact ▸ {mod}.paProof.2.2\n'
  for i,d in enumerate(deps):body+=f'  have h{i+1} := Derives.app (m := .pa) (a := {qualified(d)})\n    {fo(d)} h{i} {proof(d)}\n'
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
  peanis_table% "{core_table(f)}"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : {mod}.target = {form} := rfl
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
  q=D/(formal+'.lean')
  if q.exists():assert q.read_text()==text
  else:q.write_text(text)
 print(k,sha(p/'task.json'), 'target', hashlib.sha256(json.dumps(f,separators=(',',':')).encode()).hexdigest())
for k in sys.argv[1:]:visit(k)
for k in order:render(k)
# Plan is explicit and only actual verified components are rendered.
(D/'final-dag-plan.json').write_text(json.dumps({k:{**M[k],'path':str(M[k]['path'])} for k in order},indent=2)+'\n')
