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
common=repo/'.work/enat-power/common'; common.mkdir(exist_ok=True,parents=True)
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
P={}
N={}
def port(group,source,statement,proof):
    P.setdefault(group,[]).append((source,proof))
    if statement is not None:N[source]=statement
def pwr(a,n):
    return f'''have c := Replay.arithmetic (code {a}) {n} (code (npow {a} {n}))
    (powTopNonzero {a} {n}) (powFinite {a} {n}) (powZero {a} {n})'''
for side in ['mul','top']:
    target='mul_top' if side=='mul' else 'top_mul'
    expr='emul m ⊤' if side=='mul' else 'emul ⊤ m'
    hz='mulTopZero' if side=='mul' else 'topMulZero'
    hn='mulTopNonzero' if side=='mul' else 'topMulNonzero'
    cert=f'have c := Replay.arithmetic (code m) (code ({expr})) ({hz} m) ({hn} m)'
    port('enat_mul_top_cases',target,f'∀ {{m : ENat}}, m ≠ ((0 : Nat) : ENat) → {expr} = (⊤ : ENat)',f'''intro m hm
  {cert}
  exact (topIff _).mp (c.1.mpr (fun e => hm (injectCode e)))''')
    port('enat_mul_top_cases',target+"'",f'∀ {{m : ENat}}, {expr} = zeroOrTop m',f'''intro m
  {cert}
  by_cases h : code m = 1
  · have h' : m = ((0 : Nat) : ENat) := injectCode h
    rw [zeroOrTop, if_pos h']
    exact injectCode (c.2.mpr h)
  · have h' : m ≠ ((0 : Nat) : ENat) := fun e => h (congrArg code e)
    rw [zeroOrTop, if_neg h']
    exact (topIff _).mp (c.1.mpr h)''')
port('enat_cast_mul','natCast_mul','∀ (m n : Nat), ((Nat.mul m n : Nat) : ENat) = emul (m : ENat) (n : ENat)','''intro m n
  exact injectCode (Replay.arithmetic m n)''')
port('enat_npow_status','pow_eq_top_iff','∀ {a : ENat} {n : Nat}, npow a n = (⊤ : ENat) ↔ a = ⊤ ∧ n ≠ 0',f'''intro a n
  {pwr('a','n')}
  exact ⟨fun h => ⟨(topIff a).mp (c.1.mp ((topIff _).mpr h)).1, (c.1.mp ((topIff _).mpr h)).2⟩,
    fun h => (topIff _).mp (c.1.mpr ⟨(topIff a).mpr h.1,h.2⟩)⟩''')
port('enat_npow_status','pow_ne_top_iff','∀ {a : ENat} {n : Nat}, npow a n ≠ (⊤ : ENat) ↔ a ≠ ⊤ ∨ n = 0',f'''intro a n
  {pwr('a','n')}
  constructor
  · intro h
    by_cases ha : code a = 0
    · by_cases hn : n = 0
      · exact Or.inr hn
      · exact False.elim (h ((topIff _).mp (c.1.mpr ⟨ha,hn⟩)))
    · exact Or.inl ((finiteIff a).mp ha)
  · intro h hz
    have p := c.1.mp ((topIff _).mpr hz)
    exact h.elim (fun ha => ha ((topIff a).mp p.1)) (fun hn => p.2 hn)''')
port('enat_npow_status','pow_lt_top_iff','∀ {a : ENat} {n : Nat}, npow a n < (⊤ : ENat) ↔ a < ⊤ ∨ n = 0',f'''intro a n
  {pwr('a','n')}
  constructor
  · intro h
    have hz := (finiteLt _).mpr h
    by_cases ha : code a = 0
    · by_cases hn : n = 0
      · exact Or.inr hn
      · exact False.elim (hz (c.1.mpr ⟨ha,hn⟩))
    · exact Or.inl ((finiteLt a).mp ha)
  · intro h
    apply (finiteLt _).mp
    intro hz
    have p := c.1.mp hz
    exact h.elim (fun ha => ((finiteLt a).mpr ha) p.1) (fun hn => p.2 hn)''')
port('enat_npow_status','eq_top_of_pow','∀ {a : ENat} (n : Nat), npow a n = (⊤ : ENat) → a = ⊤',f'''intro a n h
  {pwr('a','n')}
  exact (topIff a).mp (c.1.mp ((topIff _).mpr h)).1''')
port('enat_npow_status','top_pow','∀ {n : Nat}, n ≠ 0 → npow (⊤ : ENat) n = (⊤ : ENat)',f'''intro n hn
  {pwr('⊤','n')}
  exact (topIff _).mp (c.1.mpr ⟨rfl,hn⟩)''')
port('enat_mul_payload','toNat_mul','∀ a b : ENat, ENat.toNat (emul a b) = Nat.mul (ENat.toNat a) (ENat.toNat b)','''intro a b
  cases a using ENat.recTopCoe
  · cases b using ENat.recTopCoe
    · exact (Replay.arithmetic 0 0).2.2.symm
    case coe b =>
      cases b with
      | zero => exact (Replay.arithmetic 0 0).2.2.symm
      | succ b => exact (Replay.arithmetic 0 b.succ).2.2.symm
  case coe a =>
    cases b using ENat.recTopCoe
    · cases a with
      | zero => exact (Replay.arithmetic 0 0).2.1.symm
      | succ a => exact (Replay.arithmetic a.succ 0).2.1.symm
    case coe b => exact (Replay.arithmetic a b).1''')
port('enat_tonat_add','toNat_add',None,'''intro m n hm hn
  cases m using ENat.recTopCoe
  · exact False.elim (hm rfl)
  case coe m =>
    cases n using ENat.recTopCoe
    · exact False.elim (hn rfl)
    case coe n => exact Replay.arithmetic m n''')
port('enat_tonat_sub_zero','toNat_sub',None,'''intro n hn m
  cases n using ENat.recTopCoe
  · exact False.elim (hn rfl)
  case coe n =>
    cases m using ENat.recTopCoe
    · exact (Replay.arithmetic n (0-n) (zeroSubGraph n)).symm
    · rfl''')
port('enat_code_reflexive','sub_top','∀ a : ENat, a - ⊤ = ((0 : Nat) : ENat)','''intro a
  cases a using ENat.recTopCoe <;> exact injectCode (Replay.arithmetic 1)''')
def order_alias(group,source,statement,left_guard,right_guard,scheme,nat_left=False,nat_right=False):
    # For each source, case only the fixed ENat operands; finite payload is supplied
    # by the checked PA successor-order certificate. Top cases follow order constructors.
    top_true = ("constructor\n      · intro _; exact WithBot.LT.bot_lt _\n      · intro _; exact WithBot.LE.bot_le _" if scheme=='le' else
        "constructor\n      · intro _; exact WithBot.LE.bot_le _\n      · intro _; exact WithBot.LT.bot_lt _")
    top_false = "constructor <;> intro h <;> cases h"
    finite = ("exact (castLE (m+1) n).trans ((Replay.arithmetic m n).1.trans (castLT m n).symm)" if scheme=='le' else
        "exact (castLT m (n+1)).trans ((Replay.arithmetic m n).2.trans (castLE m n).symm)")
    def lines(text,indent):
        return '\n'.join(' '*indent+x.lstrip() if i==0 else ' '*indent+x.strip() for i,x in enumerate(text.splitlines()))
    proof='intro m n'+(' h' if left_guard or right_guard else '')
    # Use a simple explicit emitted template rather than a tactic relying on imported order laws.
    if nat_left:
        proof+=f'\n  cases n using ENat.recTopCoe\n  · '+top_true.replace('\n      ','\n    ')+'\n  case coe n => '+finite
    elif nat_right:
        proof+=f'\n  cases m using ENat.recTopCoe\n  · '+top_false+'\n  case coe m => '+finite
    elif left_guard:
        proof+='\n  cases m using ENat.recTopCoe\n  · exact False.elim (h rfl)\n  case coe m =>\n    cases n using ENat.recTopCoe\n    · '+top_true+'\n    case coe n => '+finite
    else:
        proof+='\n  cases n using ENat.recTopCoe\n  · exact False.elim (h rfl)\n  case coe n =>\n    cases m using ENat.recTopCoe\n    · '+top_false+'\n    case coe m => '+finite
    port(group,source,statement,proof)
order_alias('enat_succ_order','add_one_le_iff','∀ {m n : ENat}, m ≠ ⊤ → (m + ((1 : Nat) : ENat) ≤ n ↔ m < n)',True,False,'le')
order_alias('enat_succ_order',"add_one_le_iff'",'∀ {m n : ENat}, n ≠ ⊤ → (m + ((1 : Nat) : ENat) ≤ n ↔ m < n)',False,True,'le')
order_alias('enat_succ_order','natCast_add_one_le_iff','∀ {m : Nat} {n : ENat}, (m : ENat) + ((1 : Nat) : ENat) ≤ n ↔ (m : ENat) < n',False,False,'le',nat_left=True)
order_alias('enat_succ_order','add_one_le_natCast_iff','∀ {m : ENat} {n : Nat}, m + ((1 : Nat) : ENat) ≤ (n : ENat) ↔ m < (n : ENat)',False,False,'le',nat_right=True)
order_alias('enat_succ_order','lt_add_one_iff','∀ {m n : ENat}, n ≠ ⊤ → (m < n + ((1 : Nat) : ENat) ↔ m ≤ n)',False,True,'lt')
order_alias('enat_succ_order',"lt_add_one_iff'",'∀ {m n : ENat}, m ≠ ⊤ → (m < n + ((1 : Nat) : ENat) ↔ m ≤ n)',True,False,'lt')
order_alias('enat_succ_order','lt_natCast_add_one_iff','∀ {m : ENat} {n : Nat}, m < (n : ENat) + ((1 : Nat) : ENat) ↔ m ≤ (n : ENat)',False,False,'lt',nat_right=True)
order_alias('enat_succ_order','natCast_lt_add_one_iff','∀ {m : Nat} {n : ENat}, (m : ENat) < n + ((1 : Nat) : ENat) ↔ (m : ENat) ≤ n',False,False,'lt',nat_left=True)
port('enat_succ_order','natCast_lt_succ','∀ {n : Nat}, (n : ENat) < (n : ENat) + ((1 : Nat) : ENat)','''intro n
  exact (castLT n (n+1)).mpr ((Replay.arithmetic n n).2.mpr (Nat.le_refl n))''')
port('enat_succ_order','add_one_pos','∀ {n : ENat}, ((0 : Nat) : ENat) < n + ((1 : Nat) : ENat)','''intro n
  cases n using ENat.recTopCoe
  · exact WithBot.LT.bot_lt _
  case coe n => exact (castLT 0 (n+1)).mpr ((Replay.arithmetic 0 n).2.mpr (Nat.zero_le n))''')
port('enat_one_le','one_le_iff_ne_zero','∀ {n : ENat}, ((1 : Nat) : ENat) ≤ n ↔ n ≠ ((0 : Nat) : ENat)','''intro n
  cases n using ENat.recTopCoe
  · exact ⟨fun _ h => Nat.noConfusion (congrArg code h),fun _ => WithBot.LE.bot_le _⟩
  case coe n =>
    constructor
    · intro h e
      exact (Replay.arithmetic n).mp ((castLE 1 n).mp h) (Nat.succ.inj (congrArg code e))
    · intro h
      exact (castLE 1 n).mpr ((Replay.arithmetic n).mpr (fun e => h (congrArg (fun a : Nat => (a : ENat)) e)))''')
port('enat_lt_one','lt_one_iff_eq_zero','∀ {n : ENat}, n < ((1 : Nat) : ENat) ↔ n = ((0 : Nat) : ENat)','''intro n
  cases n using ENat.recTopCoe
  · constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.noConfusion (congrArg code h))
  case coe n =>
    constructor
    · intro h; exact congrArg (fun a : Nat => (a : ENat)) ((Replay.arithmetic n).mp ((castLT n 1).mp h))
    · intro h; exact (castLT n 1).mpr ((Replay.arithmetic n).mpr (Nat.succ.inj (congrArg code h)))''')
port('enat_lt_two','lt_two_iff','∀ {n : ENat}, n < ((2 : Nat) : ENat) ↔ n ≤ ((1 : Nat) : ENat)','''intro n
  cases n using ENat.recTopCoe
  · constructor <;> intro h <;> cases h
  case coe n => exact (castLT n 2).trans ((Replay.arithmetic n).trans (castLE n 1).symm)''')

port('enat_code_reflexive','epow_natCast','∀ {x : ENat} {y : Nat}, epow x (y : ENat) = npow x y','''intro x y
  exact injectCode (Replay.arithmetic (code (npow x y)))''')
port('enat_npow_status','top_epow_top','epow (⊤ : ENat) (⊤ : ENat) = (⊤ : ENat)',f'''{pwr('⊤','1')}
  exact (topIff _).mp (c.1.mpr ⟨rfl,Nat.noConfusion⟩)''')
port('enat_npow_status','top_epow','∀ {y : ENat}, y ≠ ((0 : Nat) : ENat) → epow (⊤ : ENat) y = (⊤ : ENat)',f'''intro y hy
  cases y using ENat.recTopCoe
  · {pwr('⊤','1').replace(chr(10),chr(10)+'  ')}
    exact (topIff _).mp (c.1.mpr ⟨rfl,Nat.noConfusion⟩)
  case coe n =>
    {pwr('⊤','n').replace(chr(10),chr(10)+'  ')}
    have hn : n ≠ 0 := fun e => hy (congrArg (fun a : Nat => (a : ENat)) e)
    exact (topIff _).mp (c.1.mpr ⟨rfl,hn⟩)''')
port('enat_gt_one','epow_top','∀ {x : ENat}, ((1 : Nat) : ENat) < x → epow x (⊤ : ENat) = (⊤ : ENat)','''intro x hx
  cases x using ENat.recTopCoe
  · rfl
  case coe n =>
    have h := Replay.arithmetic n ((castLT 1 n).mp hx)
    have hn0 : (n : ENat) ≠ ((0 : Nat) : ENat) := fun e => h.1 (Nat.succ.inj (congrArg code e))
    have hn1 : (n : ENat) ≠ ((1 : Nat) : ENat) := fun e => h.2 (Nat.succ.inj (congrArg code e))
    letI : DecidableEq ENat := WithTop.decidableEq (α := Nat)
    exact (if_neg hn0).trans (if_neg hn1)''')
port('enat_le_one','le_one_iff_eq_zero_or_eq_one','∀ {n : ENat}, n ≤ ((1 : Nat) : ENat) ↔ n = ((0 : Nat) : ENat) ∨ n = ((1 : Nat) : ENat)','''intro n
  cases n using ENat.recTopCoe
  · constructor
    · intro h; cases h
    · intro h; exact h.elim (fun e => False.elim (Nat.noConfusion (congrArg code e))) (fun e => False.elim (Nat.noConfusion (congrArg code e)))
  case coe n =>
    have cert := Replay.arithmetic n
    constructor
    · intro h
      have p := cert.mp ((castLE n 1).mp h)
      by_cases h0 : n = 0
      · exact Or.inl (congrArg (fun a : Nat => (a : ENat)) h0)
      by_cases h1 : n = 1
      · exact Or.inr (congrArg (fun a : Nat => (a : ENat)) h1)
      exact False.elim (p ⟨h0,h1⟩)
    · intro h
      apply (castLE n 1).mpr
      apply cert.mpr
      intro p
      exact h.elim (fun e => p.1 (Nat.succ.inj (congrArg code e))) (fun e => p.2 (Nat.succ.inj (congrArg code e)))''')

def audit(source,alias,normalized):
    if normalized:
        return f'''import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let source := `ENat.{source}
  let proof := `Peanlib.ENatPowerExact.{alias}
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
#print axioms Peanlib.ENatPowerExact.{alias}
'''
    return f'''import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ENat.{source}
  let proof := `Peanlib.ENatPowerExact.{alias}
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
  for c in raw.type.getUsedConstants do
    unless (← collectAxioms c).isEmpty do throwError "Unexpected raw type dependency"
  let .ok true := Kernel.isDefEq env {{}} raw.type clean.type | throwError "kernel rejected exact type conversion"
  addDecl (.thmDecl {{name := `Peanlib.ENatPowerExact.checked_{alias}, levelParams := raw.levelParams, type := raw.type, value := mkConst proof}})
#print axioms Peanlib.ENatPowerExact.checked_{alias}
#print axioms Peanlib.ENatPowerExact.{alias}
'''
def buildbridge():
    base=repo/'survey/enat'
    result=run(['--root=.','-o',str(common/'SentinelBridge.olean'),'SentinelBridge.lean'],base,[mlpath],common/'sentinel.log')
    assert 'depends on axioms:' not in result.replace('does not depend on any axioms',''),result
    result=run(['--root=.','-o',str(common/'PowerBridge.olean'),'PowerBridge.lean'],root,[str(common),mlpath],common/'power-bridge.log')
    assert 'depends on axioms:' not in result.replace('does not depend on any axioms',''),result
def group(id,rows):
    d=root/'receipts'/id
    if not (d/'evidence.json').exists():print('Missing PA receipt',id,flush=True);return []
    build=repo/'.work/enat-power'/id;build.mkdir(exist_ok=True,parents=True)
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
            prefix='import Arithmetic\nimport PowerBridge\nnamespace Peanlib.ENatPowerExact\nopen Peanlib.ENatBridge Peanlib.ENatPowerBridge\n'
            statement=N[source] if normalized else f'type_of% @{full}'
            text=prefix+f'theorem {alias} : {statement} := by\n  '+proof+f'\nend Peanlib.ENatPowerExact\n#print axioms Peanlib.ENatPowerExact.{alias}\n'
            write(f,text);write(check,'import '+m+'\n'+audit(source,alias,normalized))
            theorem='Peanlib.ENatPowerExact.'+alias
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
                assert "'Peanlib.ENatPowerExact.checked_"+alias+"' does not depend on any axioms" in second,second
            exact={'theorem':theorem,'comparison_path':rel(f),'comparison_sha256':sh(f),'fresh_import_path':rel(check),'fresh_import_sha256':sh(check),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[],'source_type_axioms':deps}
            if normalized: exact.update({'normalized':True,'normalized_type':statement,'fresh_check_kind':'kernel_defeq_typed_let','fresh_import_report_path':rel(freshlog),'fresh_import_report_sha256':sh(freshlog)})
            c={'evidence_path':rel(d/'evidence.json'),'task_sha256':rec['sha256']['task'],'proof_sha256':rec['sha256']['proof'],'replay_sha256':rec['sha256']['replay'],'zero_axiom_declarations':rec['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':exact}
            entries.append({'source':full,'sourceKind':'theorem','encodingRoute':'enat-zero-sentinel-full-domain','arithmeticStatement':ar['statement'],'bridge':theorem,'bridgeFile':rel(f),'bridgeSHA256':sh(f),'bridgeKernelChecked':True,'bridgeAxioms':[],'mathlibTypeAxioms':deps,'bridgeDependencies':[{'path':rel(repo/'survey/enat/SentinelBridge.lean'),'sha256':sh(repo/'survey/enat/SentinelBridge.lean'),'axioms':[]}],'paCertificate':c})
            entries[-1]['bridgeDependencies'].append({'path':rel(root/'PowerBridge.lean'),'sha256':sh(root/'PowerBridge.lean'),'axioms':[]})
            if normalized: entries[-1].update({'normalized':True,'normalizedType':statement})
            print('EXACT',full,'normalized' if normalized else 'raw',flush=True)
        except Exception as exc:print('FAIL',full,str(exc)[-1500:],flush=True)
    write(root/('ledger-'+id+'.json'),json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':entries},ensure_ascii=False,indent=2)+'\n')
    return entries
if __name__=='__main__':
    if sys.argv[1:]==['--bridge']:buildbridge();sys.exit()
    if not (common/'PowerBridge.olean').exists():raise RuntimeError('Build bridge with --bridge first')
    selected=sys.argv[1:] or list(P)
    for id in selected:group(id,P[id])

