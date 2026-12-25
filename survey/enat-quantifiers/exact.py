"""Generate independent ENat exact source host comparisons from PA receipts."""
from pathlib import Path
import os,sys,json,hashlib,subprocess
root=Path(__file__).resolve().parent; repo=root.parent.parent
sys.stdout.reconfigure(encoding="utf8")
ws=Path(os.getenv('MATHLIB_WORKSPACE',Path.home()/'landau-windows'/'lean'))
ml=Path(os.getenv('MATHLIB_ROOT',ws/'.lake/packages/mathlib'))
assert subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD'],text=True).strip()=='0df444a360eaa60ab8c11dca51a86af692955474'
assert subprocess.check_output(['git','-C',str(ml),'status','--porcelain','--untracked-files=no'],text=True).strip()==''
mlpath=subprocess.check_output(['lake','env','node','-p','process.env.LEAN_PATH'],cwd=ws,text=True).strip().splitlines()[-1]
mlpath=os.pathsep.join(str((ws/Path(p)).resolve()) for p in mlpath.split(os.pathsep) if p)
common=repo/'.work/enat-quantifiers/common'; common.mkdir(exist_ok=True,parents=True)
types=dict(json.loads(s) for s in (repo/'survey/enat/types.ndjson').read_text(encoding='utf-8-sig').splitlines() if s.strip())
def write(path,text):path.write_text(text,encoding='utf8',newline='\n')
def sh(path):return hashlib.sha256(path.read_bytes().replace(b'\r\n',b'\n')).hexdigest()
def rel(p):return p.relative_to(repo).as_posix()
def run(args,cwd,paths,log):
    env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join(paths);env['LEAN_SRC_PATH']=''
    result=subprocess.run(['lean',*args],cwd=cwd,env=env,capture_output=True,encoding='utf8',errors='replace')
    write(log,result.stdout+result.stderr)
    if result.returncode:raise RuntimeError(result.stdout+result.stderr)
    return result.stdout+result.stderr
P={
'enat_ne_top_exists':[
('ne_top_iff_exists','''intro a
  have c := Replay.arithmetic (code a)
  constructor
  · intro hn
    obtain ⟨m,e⟩ := c.mp ((finiteIff a).mpr hn)
    exact ⟨m,injectCode e⟩
  · intro h
    obtain ⟨m,e⟩ := h
    exact (finiteIff a).mp (c.mpr ⟨m,congrArg code e⟩)''')],
'enat_top_forall_ne':[
('eq_top_iff_forall_ne','''intro a
  have c := Replay.arithmetic (code a)
  constructor
  · intro h m e
    exact c.mp ((topIff a).mpr h) m (congrArg code e)
  · intro h
    exact (topIff a).mp (c.mpr (fun m e => h m (injectCode e)))''')],
'enat_top_forall_ge':[
('eq_top_iff_forall_ge','''intro a
  have c := Replay.arithmetic (code a)
  constructor
  · intro h m
    have p := c.mp ((topIff a).mpr h)
    cases a using ENat.recTopCoe
    · exact WithBot.LE.bot_le _
    case coe a => exact (castCodeLE m a).mpr (p m Nat.noConfusion)
  · intro h
    apply (topIff a).mp
    apply c.mpr
    intro m ha
    cases a using ENat.recTopCoe
    · exact False.elim (ha rfl)
    case coe a => exact (castCodeLE m a).mp (h m)''')],
'enat_top_forall_gt':[
('eq_top_iff_forall_gt','''intro a
  have c := Replay.arithmetic (code a)
  constructor
  · intro h m
    have p := c.mp ((topIff a).mpr h)
    cases a using ENat.recTopCoe
    · exact WithBot.LT.bot_lt _
    case coe a => exact (castCodeLT m a).mpr (p m Nat.noConfusion)
  · intro h
    apply (topIff a).mp
    apply c.mpr
    intro m ha
    cases a using ENat.recTopCoe
    · exact False.elim (ha rfl)
    case coe a => exact (castCodeLT m a).mp (h m)''')],
'enat_exists_nat_gt':[
('exists_nat_gt','''intro a hn
  obtain ⟨m,bound,h⟩ := Replay.arithmetic (code a) ((finiteIff a).mpr hn)
  refine ⟨m,?_⟩
  cases a using ENat.recTopCoe
  · exact False.elim (hn rfl)
  case coe v => exact (castCodeLT v m).mpr h''')],
'enat_le_cast_iff':[
('le_natCast_iff','''intro n k
  have c := Replay.arithmetic (code n) k
  constructor
  · intro h
    have p : code n ≠ 0 ∧ code n ≤ k.succ := by
      cases n using ENat.recTopCoe
      · cases h
      case coe n => exact ⟨Nat.noConfusion,(castCodeLE n k).mp h⟩
    obtain ⟨m,hm,e⟩ := c.mp p
    exact ⟨m,(injectCode (a := (m : ENat)) (b := n) e).symm,hm⟩
  · intro h
    obtain ⟨m,e,hm⟩ := h
    have p := c.mpr ⟨m,hm,congrArg code e.symm⟩
    cases n using ENat.recTopCoe
    · exact False.elim (p.1 rfl)
    case coe n => exact (castCodeLE n k).mpr p.2''')]
}
P['enat_forall_cast_le']=[
('forall_natCast_le_iff_le','''intro m n
  have c := Replay.arithmetic (code m) (code n)
  constructor
  · intro h
    exact (codeLE m n).mpr (c.mp (fun a ha => (codeCastLE a n).mp (h a ((codeCastLE a m).mpr ha))))
  · intro h a ha
    exact (codeCastLE a n).mpr (c.mpr ((codeLE m n).mp h) a ((codeCastLE a m).mp ha))''')]
P['enat_eq_of_forall_cast_le']=[
('eq_of_forall_natCast_le_iff','''intro m n h
  exact injectCode (Replay.arithmetic (code m) (code n) (fun a => ((codeCastLE a m).symm.trans (h a)).trans (codeCastLE a n)))''')]
N={}
def audit(source,alias,normalized):
    if normalized:
        return f'''import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let source := `ENat.{source}
  let proof := `Peanlib.ENatQuantifierExact.{alias}
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "normalized theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {{}} raw.type clean.type | throwError "kernel rejected exact type conversion"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {{}} assignment | throwError "kernel rejected original-type assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ENatQuantifierExact.{alias}
'''
    return f'''import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ENat.{source}
  let proof := `Peanlib.ENatQuantifierExact.{alias}
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
  for c in raw.type.getUsedConstants do
    unless (← collectAxioms c).isEmpty do throwError "Unexpected raw type dependency"
  let .ok true := Kernel.isDefEq env {{}} raw.type clean.type | throwError "kernel rejected exact type conversion"
  addDecl (.thmDecl {{name := `Peanlib.ENatQuantifierExact.checked_{alias}, levelParams := raw.levelParams, type := raw.type, value := mkConst proof}})
#print axioms Peanlib.ENatQuantifierExact.checked_{alias}
#print axioms Peanlib.ENatQuantifierExact.{alias}
'''
def buildbridge():
    base=repo/'survey/enat'
    result=run(['--root=.','-o',str(common/'SentinelBridge.olean'),'SentinelBridge.lean'],base,[mlpath],common/'sentinel.log')
    assert 'depends on axioms:' not in result.replace('does not depend on any axioms',''),result
    result=run(['--root=.','-o',str(common/'QuantifierBridge.olean'),'QuantifierBridge.lean'],root,[str(common),mlpath],common/'quantifier.log')
    assert 'depends on axioms:' not in result.replace('does not depend on any axioms',''),result
def group(id,rows):
    d=root/'receipts'/id
    if not (d/'evidence.json').exists():print('Missing PA receipt',id,flush=True);return []
    build=repo/'.work/enat-quantifiers'/id;build.mkdir(exist_ok=True,parents=True)
    run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],d,[],build/'replay.log')
    run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],d,[str(build)],build/'arithmetic.log')
    rec=json.loads((d/'evidence.json').read_text(encoding='utf8'))
    ar=json.loads((d/'arithmetic.json').read_text(encoding='utf8'))
    entries=[]
    for source,proof in rows:
        full='ENat.'+source
        try:
            deps=types[full]
            normalized=bool(deps)
            if normalized and source not in N: print('RAW DEPENDENCIES',full,deps,flush=True);continue
            assert normalized == (source in N), (source,deps)
            alias=source.replace("'","_prime")
            m='Exact_'+alias;f=d/(m+'.lean');check=d/('Fresh_'+alias+'.lean')
            extended=id in ['enat_forall_cast_le','enat_eq_of_forall_cast_le']
            prefix='import Arithmetic\nimport SentinelBridge\n'+('import QuantifierBridge\n' if extended else '')+'namespace Peanlib.ENatQuantifierExact\nopen Peanlib.ENatBridge\n'+('open Peanlib.ENatQuantifierBridge\n' if extended else '')
            statement=N[source] if normalized else f'type_of% @{full}'
            text=prefix+f'theorem {alias} : {statement} := by\n  '+proof+f'\nend Peanlib.ENatQuantifierExact\n#print axioms Peanlib.ENatQuantifierExact.{alias}\n'
            write(f,text);write(check,'import '+m+'\n'+audit(source,alias,normalized))
            theorem='Peanlib.ENatQuantifierExact.'+alias
            env=[str(build),str(common),mlpath]
            first=run(['--root=.','-o',str(build/(m+'.olean')),f.name],d,env,build/(m+'.log'))
            assert "'"+theorem+"' does not depend on any axioms" in first,first
            second=run([check.name],d,env,build/(check.stem+'.log'))
            assert "'"+theorem+"' does not depend on any axioms" in second,second
            if normalized:
                lines=second.strip().splitlines()
                assert len(lines)==2 and sorted(json.loads(lines[0]))==sorted(deps),second
                freshlog=d/('Fresh_'+alias+'.audit.txt');write(freshlog,second.replace('\r\n','\n'))
            else:
                assert "'Peanlib.ENatQuantifierExact.checked_"+alias+"' does not depend on any axioms" in second,second
            exact={'theorem':theorem,'comparison_path':rel(f),'comparison_sha256':sh(f),'fresh_import_path':rel(check),'fresh_import_sha256':sh(check),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[],'source_type_axioms':deps}
            if normalized: exact.update({'normalized':True,'normalized_type':statement,'fresh_check_kind':'kernel_defeq_typed_let','fresh_import_report_path':rel(freshlog),'fresh_import_report_sha256':sh(freshlog)})
            c={'evidence_path':rel(d/'evidence.json'),'task_sha256':rec['sha256']['task'],'proof_sha256':rec['sha256']['proof'],'replay_sha256':rec['sha256']['replay'],'zero_axiom_declarations':rec['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':exact}
            entries.append({'source':full,'sourceKind':'theorem','encodingRoute':'enat-zero-sentinel-full-domain','arithmeticStatement':ar['statement'],'bridge':theorem,'bridgeFile':rel(f),'bridgeSHA256':sh(f),'bridgeKernelChecked':True,'bridgeAxioms':[],'mathlibTypeAxioms':deps,'bridgeDependencies':[{'path':rel(repo/'survey/enat/SentinelBridge.lean'),'sha256':sh(repo/'survey/enat/SentinelBridge.lean'),'axioms':[]}],'paCertificate':c})

            if extended: entries[-1]['bridgeDependencies'].append({'path':rel(root/'QuantifierBridge.lean'),'sha256':sh(root/'QuantifierBridge.lean'),'axioms':[]})
            if normalized: entries[-1].update({'normalized':True,'normalizedType':statement})
            print('EXACT',full,'normalized' if normalized else 'raw',flush=True)
        except Exception as exc:print('FAIL',full,str(exc)[-1500:],flush=True)
    write(root/('ledger-'+id+'.json'),json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':entries},ensure_ascii=False,indent=2)+'\n')
    return entries
if __name__=='__main__':
    if sys.argv[1:]==['--bridge']:buildbridge();sys.exit()
    if not (common/'SentinelBridge.olean').exists():raise RuntimeError('Build bridge with --bridge first')
    selected=sys.argv[1:] or list(P)
    for id in selected:group(id,P[id])

