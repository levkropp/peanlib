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
ports={
'nat_prime_one_lt':[('PNat.Prime.one_lt','prime_one_lt','{p : PNat} : pPrime p → 1 < p.val','fun h => Replay.arithmetic p.val ((primeRealize p.val).mpr h)')],
'nat_prime_two':[('PNat.prime_two','prime_two',': pPrime (Nat.succPNat 1)','(primeRealize 2).mp Replay.arithmetic')],
'nat_prime_three':[('PNat.prime_three','prime_three',': pPrime (Nat.succPNat 2)','(primeRealize 3).mp Replay.arithmetic')],
'nat_prime_five':[('PNat.prime_five','prime_five',': pPrime (Nat.succPNat 4)','(primeRealize 5).mp Replay.arithmetic')],
'nat_dvd_prime':[('PNat.dvd_prime','dvd_prime','{p m : PNat} (pp : pPrime p) : pdvd m p ↔ m = Nat.succPNat 0 ∨ m = p','''by
  have h := Replay.arithmetic p.val m.val ((primeRealize p.val).mpr pp)
  constructor
  · intro d
    by_cases e : m.val = 1
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext (h.mp (toNDvd d) e))
  · intro d
    apply fromNDvd (h.mpr ?_)
    intro ne
    exact d.elim (fun e => False.elim (ne (congrArg PNat.val e))) (congrArg PNat.val)''')],
'nat_prime_ne_one':[('PNat.Prime.ne_one','prime_ne_one','{p : PNat} : pPrime p → p ≠ Nat.succPNat 0','fun h e => Replay.arithmetic p.val ((primeRealize p.val).mpr h) (congrArg PNat.val e)')],
'nat_not_prime_one':[('PNat.not_prime_one','not_prime_one',': ¬ pPrime (Nat.succPNat 0)','fun h => Replay.arithmetic ((primeRealize 1).mpr h)')],
'nat_prime_not_dvd_one':[('PNat.Prime.not_dvd_one','prime_not_dvd_one','{p : PNat} : pPrime p → ¬ pdvd p (Nat.succPNat 0)','fun h d => Replay.arithmetic p.val ((primeRealize p.val).mpr h) (toNDvd d)')],
'pnat_cap_spec':[
 ('Nat.toPNat\'_zero','toPNat_zero',': pcap 0 = Nat.succPNat 0','Subtype.ext ((Replay.arithmetic 0 (pcap 0).val (capRealize 0)).1 rfl)'),
 ('Nat.toPNat\'_coe','toPNat_coe_all',': ∀ n : Nat, (pcap n).val = ite (0 < n) n 1','''by
  intro n
  have h := Replay.arithmetic n (pcap n).val (capRealize n)
  by_cases p : 0 < n
  · rw [if_pos p]
    exact h.2 (Nat.ne_of_gt p)
  · rw [if_neg p]
    exact h.1 (Nat.eq_zero_of_not_pos p)'''),
 ('PNat.toPNat\'_coe','toPNat_coe_pos','{n : Nat} : 0 < n → (pcap n).val = n','fun h => (Replay.arithmetic n (pcap n).val (capRealize n)).2 (Nat.ne_of_gt h)'),
 ('PNat.coe_toPNat\'','coe_toPNat','(n : PNat) : pcap n.val = n','Subtype.ext ((Replay.arithmetic n.val (pcap n.val).val (capRealize n.val)).2 (Nat.ne_of_gt n.2))'),
 ('PNat.succPNat_natPred','succPNat_natPred','(n : PNat) : Nat.succPNat n.natPred = n','Subtype.ext ((Replay.arithmetic n.val (pcap n.val).val (capRealize n.val)).2 (Nat.ne_of_gt n.2))')],
'pnat_sub_coe':[('PNat.sub_coe','sub_coe','(a b : PNat) : (psub a b).val = ite (b.val < a.val) (a.val-b.val) 1','''by
  have h := Replay.arithmetic a.val b.val (a.val-b.val) (psub a b).val (normalSubRealize a.val b.val) (subRealize a b)
  by_cases e : b.val < a.val
  · rw [if_pos e]
    exact h.1 e
  · rw [if_neg e]
    exact h.2 (Nat.le_of_not_gt e)''')],
'pnat_sub_le':[('PNat.sub_le','sub_le','(a b : PNat) : (psub a b).val ≤ a.val','Replay.arithmetic a.val b.val (psub a b).val a.2 (subRealize a b)')],
'pnat_le_sub_one_of_lt':[('PNat.le_sub_one_of_lt','le_sub_one_of_lt','{a b : PNat} (hab : a.val < b.val) : a.val ≤ (psub b (Nat.succPNat 0)).val','Replay.arithmetic a.val b.val (psub b (Nat.succPNat 0)).val a.2 hab (subRealize b (Nat.succPNat 0))')],
'pnat_add_sub_of_lt':[
 ('PNat.add_sub_of_lt','add_sub_of_lt','{a b : PNat} : a.val < b.val → padd a (psub b a) = b','fun h => Subtype.ext (Replay.arithmetic a.val b.val (psub b a).val h (subRealize b a))'),
 ('PNat.sub_add_of_lt','sub_add_of_lt','{a b : PNat} (h : b.val < a.val) : padd (psub a b) b = a','Subtype.ext ((Nat.add_comm _ _).trans (Replay.arithmetic b.val a.val (psub a b).val h (subRealize a b)))')],
'pnat_add_sub':[('PNat.add_sub','add_sub','{a b : PNat} : psub (padd a b) b = a','Subtype.ext (Replay.arithmetic a.val b.val (psub (padd a b) b).val a.2 (subRealize (padd a b) b))')],
'pnat_exists_prev':[('PNat.exists_eq_succ_of_ne_one','exists_eq_succ_of_ne_one',': ∀ {n : PNat} (_ : n ≠ Nat.succPNat 0), ∃ k : PNat, n = padd k (Nat.succPNat 0)','''by
  intro n h
  obtain ⟨a,rfl⟩ := eta n
  obtain ⟨z,e⟩ := Replay.arithmetic a (fun e => h (Subtype.ext e))
  exact ⟨Nat.succPNat z,Subtype.ext e⟩''')],
'pnat_eq_one_of_lt_two':[('PNat.eq_one_of_lt_two','eq_one_of_lt_two','{n : PNat} : n.val < 2 → n = Nat.succPNat 0','''by
  obtain ⟨a,rfl⟩ := eta n
  intro h
  exact Subtype.ext (Replay.arithmetic a h)''')],
'pnat_mod_add_div':[
 ('PNat.mod_add_div','mod_add_div','(m k : PNat) : (pmod m k).val + k.val * pdiv m k = m.val','Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k)'),
 ('PNat.div_add_mod','div_add_mod','(m k : PNat) : k.val * pdiv m k + (pmod m k).val = m.val','(Nat.add_comm _ _).trans (Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k))'),
 ('PNat.mod_add_div\'','mod_add_div_right','(m k : PNat) : (pmod m k).val + pdiv m k * k.val = m.val','(congrArg ((pmod m k).val + ·) (Nat.mul_comm _ _)).trans (Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k))'),
 ('PNat.div_add_mod\'','div_add_mod_right','(m k : PNat) : pdiv m k * k.val + (pmod m k).val = m.val','(congrArg (· + (pmod m k).val) (Nat.mul_comm _ _)).trans ((Nat.add_comm _ _).trans (Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k)))')],
'pnat_mod_le':[('PNat.mod_le','mod_le','(m k : PNat) : (pmod m k).val ≤ m.val ∧ (pmod m k).val ≤ k.val','Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k)')],
'pnat_dvd_iff_mod':[('PNat.dvd_iff\'','dvd_iff_mod','{k m : PNat} : pdvd k m ↔ pmod m k = k','''by
  have h := Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k)
  exact ⟨fun d => Subtype.ext (h.mp (toNDvd d)), fun e => fromNDvd (h.mpr (congrArg PNat.val e))⟩''')],
'pnat_mul_div_exact':[('PNat.mul_div_exact','mul_div_exact','{m k : PNat} (h : pdvd k m) : pmul k (Nat.succPNat (pdiv m k)) = m','Subtype.ext (Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k) (toNDvd h))')],
}
helper=''
def write(path,text): path.write_text(text,encoding='utf8',newline='\n')
def audit(rows):
    entries=', '.join('(``'+name+', ``Peanlib.PNatArithmeticScope.'+alias+')' for name,alias,_,_ in rows)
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
    previous=repo/'.work'/'pnat-gcd'/'common'; previous.mkdir(exist_ok=True,parents=True)
    prevsource=repo/'survey'/'pnat-gcd'
    run(['--root=.','-o',str(previous/'GraphHost.olean'),'GraphHost.lean'],prevsource,[],previous/'graph-host.log')
    run(['--root=.','-o',str(previous/'Bridge.olean'),'Bridge.lean'],prevsource,[str(previous),mlpath],previous/'bridge.log')
    common=repo/'.work'/'pnat-arith'/'common'; common.mkdir(exist_ok=True,parents=True)
    run(['--root=.','-o',str(common/'ArithmeticBridge.olean'),'ArithmeticBridge.lean'],root,[str(previous),mlpath],common/'bridge.log')
    selected=sys.argv[1:]
    ledger=[]
    for suffix,rows in ports.items():
        if selected and suffix not in selected:continue
        d=root/'receipts'/suffix; e=d/'evidence.json'
        if not e.exists(): print('No PA receipt yet:',suffix,flush=True);continue
        build=repo/'.work'/'pnat-arith'/suffix;build.mkdir(exist_ok=True,parents=True)
        alias='import ArithmeticBridge\nimport Arithmetic\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.PNatArithmeticScope\nopen Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge\n'+helper+'\n'
        for name,aliasname,statement,proof in rows: alias+=f'theorem {aliasname} {statement} := {proof}\n\n'
        alias+='end Peanlib.PNatArithmeticScope\n\n'+audit(rows)
        fresh='import ScopeExact\n\n'+audit(rows)
        write(d/'ScopeExact.lean',alias);write(d/'CheckScopeImport.lean',fresh)
        try:
            run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],d,[],build/'replay.log')
            run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],d,[str(build)],build/'arithmetic.log')
            first=run(['--root=.','-o',str(build/'ScopeExact.olean'),'ScopeExact.lean'],d,[str(build),str(repo/'.work'/'pnat-arith'/'common'),str(repo/'.work'/'pnat-gcd'/'common'),mlpath],build/'exact.log')
            second=run(['CheckScopeImport.lean'],d,[str(build),str(repo/'.work'/'pnat-arith'/'common'),str(repo/'.work'/'pnat-gcd'/'common'),mlpath],build/'fresh.log')
            for name,al,_,_ in rows:
                if f'PA exact source type zero axioms: {name}' not in first or f'PA exact source type zero axioms: {name}' not in second:raise RuntimeError('Missing audit '+name)
                receipt=json.loads(e.read_text(encoding='utf8'))
                rel=lambda f:str(f.relative_to(repo)).replace('\\','/')
                ledger.append({'source':name,'sourceKind':'theorem','encodingRoute':'positive-natural-capped-arithmetic-graph','arithmeticStatement':json.loads((d/'arithmetic.json').read_text(encoding='utf8'))['statement'],'bridge':'Peanlib.PNatArithmeticScope.'+al,'bridgeFile':rel(d/'ScopeExact.lean'),'bridgeSHA256':sha(d/'ScopeExact.lean'),'bridgeKernelChecked':True,'bridgeAxioms':[],'paCertificate':{'evidence_path':rel(e),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':{'theorem':'Peanlib.PNatArithmeticScope.'+al,'comparison_path':rel(d/'ScopeExact.lean'),'comparison_sha256':sha(d/'ScopeExact.lean'),'fresh_import_path':rel(d/'CheckScopeImport.lean'),'fresh_import_sha256':sha(d/'CheckScopeImport.lean'),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[]}}})
            print(suffix,':',len(rows),'exact ports checked',flush=True)
        except Exception as exc: print(suffix,'FAILED:',exc,flush=True)
    name='ledger.json' if not selected else 'ledger-'+'-'.join(selected)+'.json'
    write(root/name,json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':ledger},indent=2,ensure_ascii=False)+'\n')
    print('Exact checked:',len(ledger),flush=True)
if __name__=='__main__':main()