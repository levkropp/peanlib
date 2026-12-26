from pathlib import Path
import json,hashlib,subprocess,os,shutil,sys,importlib.util
root=Path(__file__).resolve().parents[3]
base=Path(__file__).resolve().parent
exec((base/'plans.py').read_text(),globals())
stockbin=root.parent/'toolchains/lean-4.33.1-linux/bin'
mathlib=root.parent/'mathlib-pinned'
libpaths=[mathlib/'.lake/build/lib/lean',*mathlib.glob('.lake/packages/*/.lake/build/lib/lean')]
stock={**os.environ,"PATH":str(stockbin)+os.pathsep+os.environ['PATH'],"LEAN_PATH":"","LEAN_SRC_PATH":""}
mathPath=os.pathsep.join(map(str,libpaths))
sha=lambda path:hashlib.sha256(Path(path).read_bytes()).hexdigest()
ledger=json.load(open(root/'sources/scope-evidence.json'))
known={e['source']:e for e in ledger['entries']}
new={}
for s,anchor,typ,proof in plans:
 assert s not in known, s
 assert known[anchor]['paCertificate']['exact_import']['kernel']
 new.setdefault(anchor,[]).append((s,typ,proof))
selected=set(sys.argv[1:]) or set(new)
def run(dir,file,out=None,host=False):
 args=[str(stockbin/'lean'),'--root=.']
 if out:args+=['-o',out]
 args+=[file]
 ev={**stock,"LEAN_PATH":os.pathsep.join([str(dir),mathPath]) if host else (str(dir) if file!='Replay.lean' else '')}
 r=subprocess.run(args,cwd=dir,env=ev,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 log=r.stdout.decode();(dir/(file+'.log')).write_text(log)
 if r.returncode:raise RuntimeError(log)
 return log
def audit(log,names):
 expected=''.join("'"+n+"' does not depend on any axioms\n" for n in names)
 if expected!=log:raise RuntimeError("wrong audit "+log[-3000:])
def clean(source):return 'p_'+source.replace('.','_').replace("'",'_prime')+'_'+hashlib.sha256(source.encode()).hexdigest()[:8]
results=[]
for anchor,aliases in new.items():
 if anchor not in selected:continue
 old=known[anchor]; c=old['paCertificate']; e=c['exact_import']; primary=root/c['evidence_path']; parent=primary.parent
 group='reuse_'+c['task_sha256'][:16];dir=base/group;dir.mkdir(exist_ok=True)
 paths={k:root/c.get(k,str(parent.relative_to(root)/f)) for k,f in [('task_path','task.json'),('proof_path','proof.json'),('replay_path','Replay.lean')]}
 for k,p in paths.items():assert sha(p)==c[k.split('_')[0]+'_sha256']
 replay=paths['replay_path']; graph=root/old['bridgeDependencies'][0]['path']; assert sha(graph)==old['bridgeDependencies'][0]['sha256']
 assert graph.name=='GraphBridge.lean'
 for p in [replay,graph]:shutil.copyfile(p,dir/p.name)
 try:
  if not (dir/'Replay.olean').exists():
   log=run(dir,'Replay.lean','Replay.olean')
   # Historical receipts exact stock audit stored in evidence.json.
   assert log==json.load(open(primary))['standalone'],(group,'standalone unequal')
  if not (dir/'GraphBridge.olean').exists():
   bridgeLog=run(dir,'GraphBridge.lean','GraphBridge.olean')
   assert 'depends on axioms:' not in bridgeLog and "'Peanlib.Structural.original' does not depend on any axioms" in bridgeLog
  support=(base/'RatValSupport.lean').read_text()+'\n'+(root/'survey/PrimeView.lean.inc').read_text()+'\n#print axioms Peanlib.MathlibView.natMonoid\n#print axioms Peanlib.MathlibView.primeIff\n#print axioms Peanlib.MathlibView.lower\n'
  (dir/'RatValSupport.lean').write_text(support)
  supportLog=run(dir,'RatValSupport.lean','RatValSupport.olean',host=True)
  assert 'depends on axioms:' not in supportLog,supportLog
  for source,typ,proof in aliases:
   short=clean(source); name='Peanlib.RatValuation.'+short; module='Exact_'+short; fresh='Fresh_'+short
   exact='import RatValSupport\nopen Peanlib.Compare Peanlib.RatValuation\nnamespace Peanlib.RatValuation\ntheorem '+short+' : '+typ+' := '+proof+'\nend Peanlib.RatValuation\n#print axioms '+name+'\n'
   (dir/(module+'.lean')).write_text(exact)
   try:
    audit(run(dir,module+'.lean',module+'.olean',host=True),[name])
    check='''import '''+module+'''
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `'''+source+'''
  let proof := `'''+name+'''
  let some (.thmInfo raw) := env.find? source | throwError "missing source declaration"
  let some (.thmInfo clean) := env.find? proof | throwError "missing saved theorem"
  let some (.thmInfo graph) := env.find? `Peanlib.Structural.original | throwError "missing natural PA interpretation"
  unless graph.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  unless clean.value.getUsedConstants.contains `Peanlib.Structural.original do throwError "PA proof dependency missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact source type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms '''+name+'\n'
    (dir/(fresh+'.lean')).write_text(check)
    log=run(dir,fresh+'.lean',host=True)
    deps=json.loads(log.splitlines()[0]); assert deps and log==json.dumps(deps,separators=(',',':'))+'\n'+"'"+name+"' does not depend on any axioms\n",log
    results.append(dict(source=source,anchor=anchor,group=group,theorem=name,typ=typ,deps=deps,module=module,fresh=fresh))
    print("EXACT",source,deps,flush=True)
   except Exception as err:print("MISS",source,str(err)[-2000:],flush=True)
 except Exception as err:print("GROUP MISS",anchor,str(err)[-3000:],flush=True)
 (base/('results-'+('-'.join(sys.argv[1:]) if sys.argv[1:] else 'all').replace('.','_')+'.json')).write_text(json.dumps(results,indent=2)+'\n')
