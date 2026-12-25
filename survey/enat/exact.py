"""Generate independent ENat exact source host comparisons from PA receipts."""
from pathlib import Path
import os,sys,json,hashlib,subprocess
root=Path(__file__).resolve().parent; repo=root.parent.parent
ws=Path(os.getenv('MATHLIB_WORKSPACE',Path.home()/'landau-windows'/'lean'))
ml=Path(os.getenv('MATHLIB_ROOT',ws/'.lake/packages/mathlib'))
assert subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD'],text=True).strip()=='0df444a360eaa60ab8c11dca51a86af692955474'
assert subprocess.check_output(['git','-C',str(ml),'status','--porcelain','--untracked-files=no'],text=True).strip()==''
mlpath=subprocess.check_output(['lake','env','node','-p','process.env.LEAN_PATH'],cwd=ws,text=True).strip().splitlines()[-1]
mlpath=os.pathsep.join(str((ws/Path(p)).resolve()) for p in mlpath.split(os.pathsep) if p)
common=repo/'.work/enat/common'; common.mkdir(exist_ok=True,parents=True)
types=dict(json.loads(s) for s in (root/'types.ndjson').read_text(encoding='utf-8-sig').splitlines() if s.strip())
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
'enat_sub_top_status':[
('sub_eq_top_iff','''intro a b
  have cert := Replay.arithmetic (code a) (code b) (code (a-b))
    (subTopResult a b) (subFiniteResult a b) (subRightTopResult a b)
  constructor
  · intro h
    have p := cert.mp ((topIff _).mpr h)
    exact ⟨(topIff a).mp p.1, (finiteIff b).mp p.2⟩
  · intro h
    exact (topIff _).mp (cert.mpr ⟨(topIff a).mpr h.1,(finiteIff b).mpr h.2⟩)'''),
('sub_ne_top_iff','''intro a b
  have cert := Replay.arithmetic (code a) (code b) (code (a-b))
    (subTopResult a b) (subFiniteResult a b) (subRightTopResult a b)
  constructor
  · intro h
    by_cases ha : code a = 0
    · by_cases hb : code b = 0
      · exact Or.inr ((topIff b).mp hb)
      · exact False.elim (h ((topIff _).mp (cert.mpr ⟨ha,hb⟩)))
    · exact Or.inl ((finiteIff a).mp ha)
  · intro h hz
    have p := cert.mp ((topIff _).mpr hz)
    exact h.elim (fun ha => ha ((topIff a).mp p.1)) (fun hb => p.2 ((topIff b).mpr hb))'''),
('top_sub_natCast','''intro n
  let a : ENat := ⊤
  let b : ENat := (n : ENat)
  have cert := Replay.arithmetic (code a) (code b) (code (a-b))
    (subTopResult a b) (subFiniteResult a b) (subRightTopResult a b)
  exact (topIff _).mp (cert.mpr ⟨rfl,Nat.noConfusion⟩)'''),
('top_sub_ofNat','''intro n _
  let a : ENat := ⊤
  let b : ENat := (n : ENat)
  have cert := Replay.arithmetic (code a) (code b) (code (a-b))
    (subTopResult a b) (subFiniteResult a b) (subRightTopResult a b)
  exact (topIff _).mp (cert.mpr ⟨rfl,Nat.noConfusion⟩)'''),
('top_sub_one','''let a : ENat := ⊤
  let b : ENat := ((1 : Nat) : ENat)
  have cert := Replay.arithmetic (code a) (code b) (code (a-b))
    (subTopResult a b) (subFiniteResult a b) (subRightTopResult a b)
  exact (topIff _).mp (cert.mpr ⟨rfl,Nat.noConfusion⟩)''')],
'enat_add_le_cancel_right':[
('add_le_add_iff_right','''intro m n k hk
  cases k using ENat.recTopCoe
  · exact False.elim (hk rfl)
  case coe k =>
    cases m using ENat.recTopCoe <;> cases n using ENat.recTopCoe
    · constructor <;> intro _ <;> exact WithBot.LE.bot_le _
    · constructor <;> intro _ <;> exact WithBot.LE.bot_le _
    · constructor <;> intro h <;> cases h
    · rename_i m n
      exact (castLE (n+k) (m+k)).trans ((Replay.arithmetic n m k).trans (castLE n m).symm)''')],
'enat_add_le_cancel_left':[
('add_le_add_iff_left','''intro m n k hk
  cases k using ENat.recTopCoe
  · exact False.elim (hk rfl)
  case coe k =>
    cases m using ENat.recTopCoe <;> cases n using ENat.recTopCoe
    · constructor <;> intro _ <;> exact WithBot.LE.bot_le _
    · constructor <;> intro _ <;> exact WithBot.LE.bot_le _
    · constructor <;> intro h <;> cases h
    · rename_i m n
      exact (castLE (k+n) (k+m)).trans ((Replay.arithmetic n m k).trans (castLE n m).symm)''')],
'enat_add_lt_cancel_right':[
('add_lt_add_iff_right','''intro m n k hk
  cases k using ENat.recTopCoe
  · exact False.elim (hk rfl)
  case coe k =>
    cases m using ENat.recTopCoe <;> cases n using ENat.recTopCoe
    · constructor <;> intro h <;> cases h
    · constructor <;> intro _ <;> exact WithBot.LT.bot_lt _
    · constructor <;> intro h <;> cases h
    · rename_i m n
      exact (castLT (n+k) (m+k)).trans ((Replay.arithmetic n m k).trans (castLT n m).symm)''')],
'enat_add_lt_cancel_left':[
('add_lt_add_iff_left','''intro m n k hk
  cases k using ENat.recTopCoe
  · exact False.elim (hk rfl)
  case coe k =>
    cases m using ENat.recTopCoe <;> cases n using ENat.recTopCoe
    · constructor <;> intro h <;> cases h
    · constructor <;> intro _ <;> exact WithBot.LT.bot_lt _
    · constructor <;> intro h <;> cases h
    · rename_i m n
      exact (castLT (k+n) (k+m)).trans ((Replay.arithmetic n m k).trans (castLT n m).symm)''')],


'enat_cast_finite':[
('natCast_ne_top','''intro a h
  exact (Replay.arithmetic a).1 ((topIff _).mpr h)'''),
('top_ne_natCast','''intro a h
  exact (Replay.arithmetic a).1 ((topIff _).mpr h.symm)'''),
('natCast_lt_top','''intro a
  exact (finiteLt _).mp (Replay.arithmetic a).1'''),
('ofNat_ne_top','''intro a _ h
  exact (Replay.arithmetic a).1 ((topIff _).mpr h)'''),
('top_ne_ofNat','''intro a _ h
  exact (Replay.arithmetic a).1 ((topIff _).mpr h.symm)'''),
('top_ne_zero','''intro h
  exact (Replay.arithmetic 0).1 ((topIff _).mpr h.symm)'''),
('zero_ne_top','''intro h
  exact (Replay.arithmetic 0).1 ((topIff _).mpr h)'''),
('top_ne_one','''intro h
  exact (Replay.arithmetic 1).1 ((topIff _).mpr h.symm)'''),
('one_ne_top','''intro h
  exact (Replay.arithmetic 1).1 ((topIff _).mpr h)'''),
('top_pos','''exact (finiteLt _).mp (Replay.arithmetic 0).1'''),
('one_lt_top','''exact (finiteLt _).mp (Replay.arithmetic 1).1''')],
'enat_cast_injective':[
('natCast_inj','''intro a b
  constructor
  · intro h; exact (Replay.arithmetic a b).mp (congrArg code h)
  · intro h; exact injectCode ((Replay.arithmetic a b).mpr h)'''),
('toNat_eq_iff','''intro m n hn
  cases m using ENat.recTopCoe
  · constructor
    · intro h; exact False.elim (hn h.symm)
    · intro h; have e := congrArg code h; exact False.elim (Nat.noConfusion e)
  case coe m =>
    constructor
    · intro h; exact injectCode ((Replay.arithmetic m n).mpr h)
    · intro h; exact (Replay.arithmetic m n).mp (congrArg code h)''')],
'enat_cast_le':[
('natCast_le_natCast','''intro a b
  exact (castCodeLE a b).trans (Replay.arithmetic a b)'''),
('toNat_le_of_le_natCast','''intro m n h
  cases m using ENat.recTopCoe
  · cases h
  case coe m => exact (Replay.arithmetic m n).mp ((castCodeLE m n).mp h)'''),
('toNat_le_toNat','''intro m n h hn
  cases n using ENat.recTopCoe
  · exact False.elim (hn rfl)
  case coe n =>
    cases m using ENat.recTopCoe
    · cases h
    case coe m => exact (Replay.arithmetic m n).mp ((castCodeLE m n).mp h)'''),
('natCast_toNat_le_self','''intro a
  cases a using ENat.recTopCoe
  · exact WithBot.LE.bot_le _
  case coe a => exact (castCodeLE a a).mpr ((Replay.arithmetic a a).mpr (Nat.le_refl a))''')],
'enat_cast_lt':[
('natCast_lt_natCast','''intro a b
  exact (castCodeLT a b).trans (Replay.arithmetic a b)''')],
'enat_add_finite':[
('add_lt_top','''intro a b
  have cert := Replay.arithmetic (code a) (code b) (code (a+b))
    (addZeroCode a b) (addZeroCodeR a b) (addFiniteCode a b)
  constructor
  · intro h
    have h' := cert.mp ((finiteLt _).mpr h)
    exact ⟨(finiteLt a).mp h'.1, (finiteLt b).mp h'.2⟩
  · intro h
    exact (finiteLt _).mp (cert.mpr ⟨(finiteLt a).mpr h.1, (finiteLt b).mpr h.2⟩)'''),
('add_eq_top','''intro a b
  have cert := Replay.arithmetic (code a) (code b) (code (a+b))
    (addZeroCode a b) (addZeroCodeR a b) (addFiniteCode a b)
  constructor
  · intro h
    by_cases ha : code a = 0
    · exact Or.inl ((topIff a).mp ha)
    by_cases hb : code b = 0
    · exact Or.inr ((topIff b).mp hb)
    exact False.elim ((cert.mpr ⟨ha,hb⟩) ((topIff _).mpr h))
  · intro h
    by_cases hz : code (a+b) = 0
    · exact (topIff _).mp hz
    have hf := cert.mp hz
    exact False.elim (h.elim (fun ha => hf.1 ((topIff a).mpr ha))
      (fun hb => hf.2 ((topIff b).mpr hb)))''')],
'enat_tonat_reconstruct':[
('natCast_toNat_eq_self','''intro a
  have cert := Replay.arithmetic (code a) (ENat.toNat a) (toNatTopCode a) (toNatFiniteCode a)
  exact ⟨fun h => (finiteIff a).mp (cert.mp (congrArg code h)),
    fun h => injectCode (cert.mpr ((finiteIff a).mpr h))⟩''')],
'enat_finite_code':[
('toNat_pos','''intro a h hn
  cases a using ENat.recTopCoe
  · exact False.elim (hn rfl)
  case coe a =>
    exact (Replay.arithmetic a).mp (fun e => h (congrArg (fun n : Nat => (n : ENat)) e))''')],
'enat_succ_zero_value':[
('toNat_eq_zero','''intro n
  cases n using ENat.recTopCoe
  · exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  case coe n =>
    constructor
    · intro h; exact Or.inl (injectCode ((Replay.arithmetic n).mpr h))
    · intro h
      cases h with
      | inl h => exact (Replay.arithmetic n).mp (congrArg code h)
      | inr h => exact False.elim (Nat.noConfusion (congrArg code h))''')],
'enat_identity':[
('natCast_zero','''exact injectCode (Replay.arithmetic 1)'''),
('natCast_one','''exact injectCode (Replay.arithmetic 2)'''),
('toNat_zero','''exact Replay.arithmetic 0'''),
('toNat_one','''exact Replay.arithmetic 1'''),
('toNat_top','''exact Replay.arithmetic 0'''),
('natCast_sub','''intro a b
  exact injectCode (Replay.arithmetic (Nat.succ (a-b)))''')],
'enat_add_cast':[
('natCast_add','''intro a b
  exact injectCode (Replay.arithmetic a b)''')]
}
# Normalized, definitionally identical statement strings are supplied only after
# actual raw source-type audit. The first tranche starts with direct clean types.
N={
 'top_sub_one':'(⊤ : ENat) - ((1 : Nat) : ENat) = (⊤ : ENat)',
'top_ne_zero':'(⊤ : ENat) ≠ ((0 : Nat) : ENat)',
'zero_ne_top':'((0 : Nat) : ENat) ≠ (⊤ : ENat)',
'top_ne_one':'(⊤ : ENat) ≠ ((1 : Nat) : ENat)',
'one_ne_top':'((1 : Nat) : ENat) ≠ (⊤ : ENat)',
'top_pos':'((0 : Nat) : ENat) < (⊤ : ENat)',
'one_lt_top':'((1 : Nat) : ENat) < (⊤ : ENat)',
'natCast_zero':'((0 : Nat) : ENat) = ((0 : Nat) : ENat)',
'natCast_one':'((1 : Nat) : ENat) = ((1 : Nat) : ENat)',
'toNat_zero':'ENat.toNat ((0 : Nat) : ENat) = 0',
'toNat_one':'ENat.toNat ((1 : Nat) : ENat) = 1',
'toNat_pos':'∀ {n : ENat}, n ≠ ((0 : Nat) : ENat) → n ≠ (⊤ : ENat) → 0 < ENat.toNat n',
'toNat_eq_zero':'∀ {n : ENat}, ENat.toNat n = 0 ↔ n = ((0 : Nat) : ENat) ∨ n = (⊤ : ENat)'
}
def audit(source,alias,normalized):
    if normalized:
        return f'''import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let source := `ENat.{source}
  let proof := `Peanlib.ENatExact.{alias}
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
#print axioms Peanlib.ENatExact.{alias}
'''
    return f'''import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ENat.{source}
  let proof := `Peanlib.ENatExact.{alias}
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
  for c in raw.type.getUsedConstants do
    unless (← collectAxioms c).isEmpty do throwError "Unexpected raw type dependency"
  let .ok true := Kernel.isDefEq env {{}} raw.type clean.type | throwError "kernel rejected exact type conversion"
  addDecl (.thmDecl {{name := `Peanlib.ENatExact.checked_{alias}, levelParams := raw.levelParams, type := raw.type, value := mkConst proof}})
#print axioms Peanlib.ENatExact.checked_{alias}
#print axioms Peanlib.ENatExact.{alias}
'''
def buildbridge():
    result=run(['--root=.','-o',str(common/'SentinelBridge.olean'),'SentinelBridge.lean'],root,[mlpath],common/'bridge.log')
    assert 'sorryAx' not in result and 'depends on axioms:' not in result.replace('does not depend on any axioms',''),result
    result=run(['--root=.','-o',str(common/'SentinelExtendedBridge.olean'),'SentinelExtendedBridge.lean'],root,[str(common),mlpath],common/'extended-bridge.log')
    assert 'depends on axioms:' not in result.replace('does not depend on any axioms',''),result
def group(id,rows):
    d=root/'receipts'/id
    if not (d/'evidence.json').exists():print('Missing PA receipt',id,flush=True);return []
    build=repo/'.work/enat'/id;build.mkdir(exist_ok=True,parents=True)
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
            extended=id=='enat_sub_top_status'
            prefix='import Arithmetic\nimport SentinelBridge\n'+('import SentinelExtendedBridge\n' if extended else '')+'namespace Peanlib.ENatExact\nopen Peanlib.ENatBridge\n'+('open Peanlib.ENatExtendedBridge\n' if extended else '')
            statement=N[source] if normalized else f'type_of% @{full}'
            text=prefix+f'theorem {alias} : {statement} := by\n  '+proof+f'\nend Peanlib.ENatExact\n#print axioms Peanlib.ENatExact.{alias}\n'
            write(f,text);write(check,'import '+m+'\n'+audit(source,alias,normalized))
            theorem='Peanlib.ENatExact.'+alias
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
                assert "'Peanlib.ENatExact.checked_"+alias+"' does not depend on any axioms" in second,second
            exact={'theorem':theorem,'comparison_path':rel(f),'comparison_sha256':sh(f),'fresh_import_path':rel(check),'fresh_import_sha256':sh(check),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[],'source_type_axioms':deps}
            if normalized: exact.update({'normalized':True,'normalized_type':statement,'fresh_check_kind':'kernel_defeq_typed_let','fresh_import_report_path':rel(freshlog),'fresh_import_report_sha256':sh(freshlog)})
            c={'evidence_path':rel(d/'evidence.json'),'task_sha256':rec['sha256']['task'],'proof_sha256':rec['sha256']['proof'],'replay_sha256':rec['sha256']['replay'],'zero_axiom_declarations':rec['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':exact}
            entries.append({'source':full,'sourceKind':'theorem','encodingRoute':'enat-zero-sentinel-full-domain','arithmeticStatement':ar['statement'],'bridge':theorem,'bridgeFile':rel(f),'bridgeSHA256':sh(f),'bridgeKernelChecked':True,'bridgeAxioms':[],'mathlibTypeAxioms':deps,'bridgeDependencies':[{'path':rel(root/'SentinelBridge.lean'),'sha256':sh(root/'SentinelBridge.lean'),'axioms':[]}],'paCertificate':c})
            if extended: entries[-1]['bridgeDependencies'].append({'path':rel(root/'SentinelExtendedBridge.lean'),'sha256':sh(root/'SentinelExtendedBridge.lean'),'axioms':[]})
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

