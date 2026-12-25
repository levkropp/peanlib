"""Exact PNat Mathlib source types from standalone PA arithmetic imports."""
from pathlib import Path
import json, os, subprocess, sys, hashlib
root=Path(__file__).resolve().parent
repo=root.parent.parent
workspace=Path(os.environ.get('MATHLIB_WORKSPACE',r'C:\Users\Med\landau-windows\lean'))
mathlib=Path(os.environ.get('MATHLIB_ROOT',workspace/'.lake/packages/mathlib'))
assert subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()=='0df444a360eaa60ab8c11dca51a86af692955474'
assert subprocess.check_output(['git','-C',str(mathlib),'status','--porcelain','--untracked-files=no'],text=True).strip()==''
mlpath=subprocess.check_output(['lake','env','node','-p','process.env.LEAN_PATH'],cwd=workspace,text=True).strip().splitlines()[-1]
mlpath=os.pathsep.join(str((workspace/Path(p)).resolve()) for p in mlpath.split(os.pathsep) if p)
helper='''private theorem eta (n : PNat) : ∃ a : Nat, n = Nat.succPNat a := by
  cases n with
  | mk n h =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ a => exact ⟨a, rfl⟩
'''
ports={
'pos_succ': [('PNat.pos','pnat_pos','(n : PNat) : 0 < (n : Nat)','by\n  obtain ⟨a, rfl⟩ := eta n\n  exact Replay.arithmetic a')],
'ne_zero': [('PNat.ne_zero','pnat_ne_zero','(n : PNat) : (n : Nat) ≠ 0','by\n  obtain ⟨a, rfl⟩ := eta n\n  exact Replay.arithmetic a')],
'one_le': [('PNat.one_le','pnat_one_le','(n : PNat) : 1 ≤ (n : Nat)','by\n  obtain ⟨a, rfl⟩ := eta n\n  exact Replay.arithmetic a')],
'not_lt_one': [('PNat.not_lt_one','pnat_not_lt_one','(n : PNat) : ¬(n : Nat) < 1','by\n  obtain ⟨a, rfl⟩ := eta n\n  exact Replay.arithmetic a')],
'succ_inj': [
 ('Nat.succPNat_inj','nat_succPNat_inj','{n m : Nat} : Nat.succPNat n = Nat.succPNat m ↔ n = m','⟨fun h => (Replay.arithmetic n m).mp (congrArg PNat.val h), congrArg Nat.succPNat⟩'),
 ('Nat.succPNat_injective','nat_succPNat_injective',': Function.Injective Nat.succPNat','fun _ _ h => (Replay.arithmetic _ _).mp (congrArg PNat.val h)'),
 ('PNat.natPred_inj','pnat_natPred_inj','{m n : PNat} : m.natPred = n.natPred ↔ m = n','by\n  obtain ⟨a, rfl⟩ := eta m\n  obtain ⟨b, rfl⟩ := eta n\n  exact ⟨congrArg Nat.succPNat, fun h => (Replay.arithmetic a b).mp (congrArg PNat.val h)⟩'),
 ('PNat.natPred_injective','pnat_natPred_injective',': Function.Injective PNat.natPred','fun _ _ h => pnat_natPred_inj.mp h'),
 ('PNat.eq','pnat_eq','{m n : PNat} : (m : Nat) = n → m = n','by\n  obtain ⟨a, rfl⟩ := eta m\n  obtain ⟨b, rfl⟩ := eta n\n  intro h\n  exact congrArg Nat.succPNat ((Replay.arithmetic a b).mp h)'),
 ('PNat.coe_injective','pnat_coe_injective',': Function.Injective PNat.val','fun _ _ h => pnat_eq h'),
 ('PNat.coe_inj','pnat_coe_inj','{m n : PNat} : (m : Nat) = n ↔ m = n','⟨pnat_eq, congrArg PNat.val⟩'),
 ('PNat.coe_eq_one_iff','pnat_coe_eq_one_iff','{m : PNat} : (m : Nat) = 1 ↔ m = Nat.succPNat 0','by\n  obtain ⟨a, rfl⟩ := eta m\n  exact ⟨fun h => congrArg Nat.succPNat ((Replay.arithmetic a 0).mp h), congrArg PNat.val⟩'),
],
'succ_le_iff': [
 ('Nat.succPNat_le_succPNat','nat_succPNat_le_succPNat','{m n : Nat} : m.succ ≤ n.succ ↔ m ≤ n','Replay.arithmetic m n'),
 ('Nat.succPNat_mono','nat_succPNat_mono',': ∀ ⦃m n : Nat⦄, m ≤ n → m.succ ≤ n.succ','fun _ _ h => (Replay.arithmetic _ _).mpr h'),
 ('PNat.natPred_le_natPred','pnat_natPred_le_natPred','{m n : PNat} : m.natPred ≤ n.natPred ↔ (m : Nat) ≤ n','by\n  obtain ⟨a, rfl⟩ := eta m\n  obtain ⟨b, rfl⟩ := eta n\n  exact (Replay.arithmetic a b).symm'),
 ('PNat.natPred_monotone','pnat_natPred_monotone',': ∀ ⦃m n : PNat⦄, (m : Nat) ≤ n → m.natPred ≤ n.natPred','fun _ _ h => pnat_natPred_le_natPred.mpr h'),
],
'succ_lt_iff': [
 ('Nat.succPNat_lt_succPNat','nat_succPNat_lt_succPNat','{m n : Nat} : m.succ < n.succ ↔ m < n','Replay.arithmetic m n'),
 ('Nat.succPNat_strictMono','nat_succPNat_strictMono',': ∀ ⦃m n : Nat⦄, m < n → m.succ < n.succ','fun _ _ h => (Replay.arithmetic _ _).mpr h'),
 ('PNat.natPred_lt_natPred','pnat_natPred_lt_natPred','{m n : PNat} : m.natPred < n.natPred ↔ (m : Nat) < n','by\n  obtain ⟨a, rfl⟩ := eta m\n  obtain ⟨b, rfl⟩ := eta n\n  exact (Replay.arithmetic a b).symm'),
 ('PNat.natPred_strictMono','pnat_natPred_strictMono',': ∀ ⦃m n : PNat⦄, (m : Nat) < n → m.natPred < n.natPred','fun _ _ h => pnat_natPred_lt_natPred.mpr h'),
],
'left_pred_add_one': [('PNat.one_add_natPred','pnat_one_add_natPred','(n : PNat) : 1 + n.natPred = n','by\n  obtain ⟨a, rfl⟩ := eta n\n  exact Replay.arithmetic a')],
'right_pred_add_one': [('PNat.natPred_add_one','pnat_natPred_add_one','(n : PNat) : n.natPred + 1 = n','by\n  obtain ⟨a, rfl⟩ := eta n\n  exact Replay.arithmetic a')],
'lt_add_left': [('PNat.lt_add_left','pnat_lt_add_left','(n m : PNat) : (n : Nat) < (m : Nat) + (n : Nat)','by\n  obtain ⟨a, rfl⟩ := eta n\n  obtain ⟨b, rfl⟩ := eta m\n  exact Replay.arithmetic a b')],
'lt_add_right': [('PNat.lt_add_right','pnat_lt_add_right','(n m : PNat) : (n : Nat) < (n : Nat) + (m : Nat)','by\n  obtain ⟨a, rfl⟩ := eta n\n  obtain ⟨b, rfl⟩ := eta m\n  exact Replay.arithmetic a b')],
'lt_succ_self': [('PNat.lt_succ_self','pnat_lt_succ_self','(a : PNat) : (a : Nat) < Nat.succ (a : Nat)','by\n  obtain ⟨n, rfl⟩ := eta a\n  exact Replay.arithmetic n')],
'le_one_iff': [('PNat.le_one_iff','pnat_le_one_iff','{n : PNat} : (n : Nat) ≤ 1 ↔ n = Nat.succPNat 0','by\n  obtain ⟨a, rfl⟩ := eta n\n  exact ⟨fun h => Subtype.ext ((Replay.arithmetic a).mp h), fun h => (Replay.arithmetic a).mpr (congrArg PNat.val h)⟩')],
'one_lt_of_lt': [('PNat.one_lt_of_lt','pnat_one_lt_of_lt','{a b : PNat} (hab : (a : Nat) < b) : 1 < (b : Nat)','by\n  obtain ⟨n, rfl⟩ := eta a\n  obtain ⟨m, rfl⟩ := eta b\n  exact Replay.arithmetic n m hab')],
'lt_add_one_iff': [('PNat.lt_add_one_iff','pnat_lt_add_one_iff',': ∀ {a b : PNat}, (a : Nat) < (b : Nat) + 1 ↔ (a : Nat) ≤ b','by\n  intro a b\n  obtain ⟨n, rfl⟩ := eta a\n  obtain ⟨m, rfl⟩ := eta b\n  exact Replay.arithmetic n m')],
'add_one_le_iff': [('PNat.add_one_le_iff','pnat_add_one_le_iff',': ∀ {a b : PNat}, (a : Nat) + 1 ≤ b ↔ (a : Nat) < b','by\n  intro a b\n  obtain ⟨n, rfl⟩ := eta a\n  obtain ⟨m, rfl⟩ := eta b\n  exact Replay.arithmetic n m')],
}
# Normalize the proof-valued PNat multiplication instance to its exact
# definitionally equal subtype representation; no original dvd theorem used.
helper += '''private def pmul (a b : PNat) : PNat :=
  ⟨(a : Nat) * (b : Nat), Nat.mul_pos a.2 b.2⟩
private def pdvd (a b : PNat) : Prop := ∃ c : PNat, b = pmul a c
private def ndvd (a b : Nat) : Prop := ∃ c : Nat, b = a * c
'''
ports.update({
'dvd_iff': [('PNat.dvd_iff','pnat_dvd_iff','{k m : PNat} : pdvd k m ↔ ndvd (k : Nat) (m : Nat)','''by
  obtain ⟨a, rfl⟩ := eta k
  obtain ⟨b, rfl⟩ := eta m
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨t, rfl⟩ := eta c
    obtain ⟨q, hq⟩ := (Replay.arithmetic a b).mp ⟨t, (congrArg PNat.val h).symm⟩
    exact ⟨q, hq.symm⟩
  · rintro ⟨q, hq⟩
    obtain ⟨t, ht⟩ := (Replay.arithmetic a b).mpr ⟨q, hq.symm⟩
    exact ⟨Nat.succPNat t, Subtype.ext ht.symm⟩''')],
'le_of_dvd': [('PNat.le_of_dvd','pnat_le_of_dvd','{m n : PNat} : pdvd m n → (m : Nat) ≤ n','''by
  obtain ⟨a, rfl⟩ := eta m
  obtain ⟨b, rfl⟩ := eta n
  rintro ⟨c, h⟩
  exact Replay.arithmetic a b ⟨(c : Nat), (congrArg PNat.val h).symm⟩''')],
'dvd_antisymm': [('PNat.dvd_antisymm','pnat_dvd_antisymm','{m n : PNat} : pdvd m n → pdvd n m → m = n','''by
  obtain ⟨a, rfl⟩ := eta m
  obtain ⟨b, rfl⟩ := eta n
  rintro ⟨c, hc⟩ ⟨d, hd⟩
  exact Subtype.ext (Replay.arithmetic a b ⟨(c : Nat), (congrArg PNat.val hc).symm⟩ ⟨(d : Nat), (congrArg PNat.val hd).symm⟩)''')],
'dvd_one_iff': [('PNat.dvd_one_iff','pnat_dvd_one_iff','(n : PNat) : pdvd n (Nat.succPNat 0) ↔ n = Nat.succPNat 0','''by
  obtain ⟨a, rfl⟩ := eta n
  constructor
  · rintro ⟨c, hc⟩
    exact Subtype.ext ((Replay.arithmetic a).mp ⟨(c : Nat), (congrArg PNat.val hc).symm⟩)
  · intro e
    have h : a.succ = 1 := congrArg PNat.val e
    obtain ⟨q, hq⟩ := (Replay.arithmetic a).mpr h
    cases q with
    | zero => exact False.elim ((Nat.noConfusion (show 0 = 1 from hq)) : False)
    | succ t => exact ⟨Nat.succPNat t, Subtype.ext hq.symm⟩''')],
'pos_of_div_pos': [('PNat.pos_of_div_pos','pnat_pos_of_div_pos','{n : PNat} {a : Nat} (h : ndvd a (n : Nat)) : 0 < a','''by
  obtain ⟨b, rfl⟩ := eta n
  obtain ⟨q, hq⟩ := h
  exact Replay.arithmetic a b ⟨q, hq.symm⟩''')],
})
def write(path,text): path.write_text(text,encoding='utf8',newline='\n')
def audit(rows):
    entries=', '.join('(``'+name+', ``Peanlib.PNatScope.'+alias+')' for name,alias,_,_ in rows)
    return '''open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [ENTRY_LIST]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
'''.replace('ENTRY_LIST',entries)

def run(args,cwd,paths,log):
    e=os.environ.copy();e['LEAN_PATH']=os.pathsep.join(paths);e['LEAN_SRC_PATH']=''
    r=subprocess.run(['lean',*args],cwd=cwd,env=e,capture_output=True,encoding='utf8',errors='replace')
    write(log,r.stdout+r.stderr)
    if r.returncode:
        print(log.read_text(encoding='utf8'),flush=True);raise RuntimeError(f'Lean failed ({r.returncode}): {args}')
    return r.stdout+r.stderr

def sha(path): return hashlib.sha256(path.read_bytes().replace(b'\r\n',b'\n')).hexdigest()

def main():
    selected=sys.argv[1:]
    ledger=[]
    for suffix,rows in ports.items():
        if selected and suffix not in selected:continue
        d=root/'receipts'/('pnat_'+suffix); e=d/'evidence.json'
        if not e.exists(): print('No PA receipt yet:',suffix,flush=True);continue
        build=repo/'.work'/'pnat'/suffix;build.mkdir(exist_ok=True,parents=True)
        alias='import Mathlib.Data.PNat.Basic\nimport Arithmetic\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.PNatScope\n'+helper+'\n'
        for name,aliasname,statement,proof in rows: alias+=f'theorem {aliasname} {statement} := {proof}\n\n'
        alias+='end Peanlib.PNatScope\n\n'+audit(rows)
        fresh='import ScopeExact\n\n'+audit(rows)
        write(d/'ScopeExact.lean',alias);write(d/'CheckScopeImport.lean',fresh)
        try:
            run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],d,[],build/'replay.log')
            run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],d,[str(build)],build/'arithmetic.log')
            first=run(['--root=.','-o',str(build/'ScopeExact.olean'),'ScopeExact.lean'],d,[str(build),mlpath],build/'exact.log')
            second=run(['CheckScopeImport.lean'],d,[str(build),mlpath],build/'fresh.log')
            for name,al,_,_ in rows:
                if f'PA exact source type zero axioms: {name}' not in first or f'PA exact source type zero axioms: {name}' not in second:raise RuntimeError('Missing audit '+name)
                receipt=json.loads(e.read_text(encoding='utf8'))
                rel=lambda f:str(f.relative_to(repo)).replace('\\','/')
                ledger.append({'source':name,'sourceKind':'theorem','encodingRoute':'positive-natural-successor-coordinate','arithmeticStatement':json.loads((d/'arithmetic.json').read_text(encoding='utf8'))['statement'],'bridge':'Peanlib.PNatScope.'+al,'bridgeFile':rel(d/'ScopeExact.lean'),'bridgeSHA256':sha(d/'ScopeExact.lean'),'bridgeKernelChecked':True,'bridgeAxioms':[],'paCertificate':{'evidence_path':rel(e),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':{'theorem':'Peanlib.PNatScope.'+al,'comparison_path':rel(d/'ScopeExact.lean'),'comparison_sha256':sha(d/'ScopeExact.lean'),'fresh_import_path':rel(d/'CheckScopeImport.lean'),'fresh_import_sha256':sha(d/'CheckScopeImport.lean'),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[]}}})
            print(suffix,':',len(rows),'exact ports checked',flush=True)
        except Exception as exc: print(suffix,'FAILED:',exc,flush=True)
    name='ledger.json' if not selected else 'ledger-'+'-'.join(selected)+'.json'
    write(root/name,json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':ledger},indent=2,ensure_ascii=False)+'\n')
    print('Exact checked:',len(ledger),flush=True)
if __name__=='__main__':main()