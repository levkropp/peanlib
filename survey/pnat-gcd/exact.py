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
'gcd_unique':[('PNat.gcd_coe','gcd_coe','(n m : PNat) : (pgcd n m).val = Nat.gcd n.val m.val','Replay.arithmetic n.val m.val (pgcd n m).val (Nat.gcd n.val m.val) (greal n m) (gcdRealize n.val m.val)')],
'lcm_unique':[('PNat.lcm_coe','lcm_coe','(n m : PNat) : (plcm n m).val = Nat.lcm n.val m.val','Replay.arithmetic n.val m.val (plcm n m).val (Nat.lcm n.val m.val) (lreal n m) (lcmRealize n.val m.val)')],
'gcd_dvd_left':[('PNat.gcd_dvd_left','gcd_dvd_left','(n m : PNat) : pdvd (pgcd n m) n','fromNDvd (Replay.arithmetic n.val m.val (pgcd n m).val (greal n m))')],
'gcd_dvd_right':[('PNat.gcd_dvd_right','gcd_dvd_right','(n m : PNat) : pdvd (pgcd n m) m','fromNDvd (Replay.arithmetic n.val m.val (pgcd n m).val (greal n m))')],
'dvd_gcd':[('PNat.dvd_gcd','dvd_gcd','{m n k : PNat} (hm : pdvd k m) (hn : pdvd k n) : pdvd k (pgcd m n)','fromNDvd (Replay.arithmetic m.val n.val (pgcd m n).val k.val (greal m n) (toNDvd hm) (toNDvd hn))')],
'dvd_lcm_left':[('PNat.dvd_lcm_left','dvd_lcm_left','(n m : PNat) : pdvd n (plcm n m)','fromNDvd (Replay.arithmetic n.val m.val (plcm n m).val (lreal n m))')],
'dvd_lcm_right':[('PNat.dvd_lcm_right','dvd_lcm_right','(n m : PNat) : pdvd m (plcm n m)','fromNDvd (Replay.arithmetic n.val m.val (plcm n m).val (lreal n m))')],
'lcm_dvd':[('PNat.lcm_dvd','lcm_dvd','{m n k : PNat} (hm : pdvd m k) (hn : pdvd n k) : pdvd (plcm m n) k','fromNDvd (Replay.arithmetic m.val n.val (plcm m n).val k.val (lreal m n) (toNDvd hm) (toNDvd hn))')],
'gcd_mul_lcm':[('PNat.gcd_mul_lcm','gcd_mul_lcm','(n m : PNat) : pmul (pgcd n m) (plcm n m) = pmul n m','Subtype.ext (Replay.arithmetic n.val m.val (pgcd n m).val (plcm n m).val (greal n m) (lreal n m))')],
'coprime_iff_gcd_one':[('PNat.coprime_coe','coprime_coe','{m n : PNat} : Nat.gcd m.val n.val = 1 ↔ pco m n','''by
  have h := Replay.arithmetic m.val n.val (pgcd m n).val (greal m n)
  exact ⟨fun e => (creal m n).mp (h.mpr e), fun c => h.mp ((creal m n).mpr c)⟩''')],
'coprime_symm':[('PNat.Coprime.symm','coprime_symm','{m n : PNat} : pco m n → pco n m','fun h => (creal n m).mp (Replay.arithmetic m.val n.val ((creal m n).mpr h))')],
'nat_coprime_one_left_iff':[('PNat.one_coprime','one_coprime','{n : PNat} : pco (Nat.succPNat 0) n','(creal (Nat.succPNat 0) n).mp ((Replay.arithmetic n.val).mpr (fun h => h))'),('PNat.coprime_one','coprime_one','{n : PNat} : pco n (Nat.succPNat 0)','(creal n (Nat.succPNat 0)).mp (flipC ((Replay.arithmetic n.val).mpr (fun h => h)))')],
'nat_coprime_of_dvd_left':[('PNat.Coprime.coprime_dvd_left','coprime_dvd_left','{m k n : PNat} : pdvd m k → pco k n → pco m n','fun h c => (creal m n).mp (Replay.arithmetic m.val k.val n.val (toNDvd h) ((creal k n).mpr c))')],
'pnat_gcd_comm':[('PNat.gcd_comm','gcd_comm','{m n : PNat} : pgcd m n = pgcd n m','Subtype.ext (Replay.arithmetic m.val n.val (pgcd m n).val (pgcd n m).val (greal m n) (greal n m))')],
'pnat_gcd_eq_left':[
 ('PNat.gcd_eq_left_iff_dvd','gcd_eq_left_iff_dvd','{m n : PNat} : pgcd m n = m ↔ pdvd m n','''by
  have h := Replay.arithmetic m.val n.val (pgcd m n).val (greal m n)
  exact ⟨fun e => fromNDvd (h.mp (congrArg PNat.val e)), fun d => Subtype.ext (h.mpr (toNDvd d))⟩'''),
 ('PNat.gcd_eq_right_iff_dvd','gcd_eq_right_iff_dvd','{m n : PNat} : pgcd n m = m ↔ pdvd m n','''by
  have h := Replay.arithmetic m.val n.val (pgcd n m).val (flipG (greal n m))
  exact ⟨fun e => fromNDvd (h.mp (congrArg PNat.val e)), fun d => Subtype.ext (h.mpr (toNDvd d))⟩''')],
'pnat_gcd_one':[
 ('PNat.one_gcd','one_gcd','{n : PNat} : pgcd (Nat.succPNat 0) n = Nat.succPNat 0','Subtype.ext (Replay.arithmetic n.val (pgcd (Nat.succPNat 0) n).val (greal (Nat.succPNat 0) n))'),
 ('PNat.gcd_one','gcd_one','{n : PNat} : pgcd n (Nat.succPNat 0) = Nat.succPNat 0','Subtype.ext (Replay.arithmetic n.val (pgcd n (Nat.succPNat 0)).val (flipG (greal n (Nat.succPNat 0))))')],
'pnat_gcd_cancel_factor':[
 ('PNat.Coprime.gcd_mul_left_cancel','gcd_mul_left_cancel','(m : PNat) {n k : PNat} : pco k n → pgcd (pmul k m) n = pgcd m n','''by
  intro h
  have g₂ : grel n.val (m.val*k.val) (pgcd (pmul k m) n).val := by
    rw [Nat.mul_comm m.val k.val]
    exact flipG (greal (pmul k m) n)
  exact Subtype.ext (Replay.arithmetic n.val m.val k.val (pgcd m n).val (pgcd (pmul k m) n).val (flipC ((creal k n).mpr h)) (flipG (greal m n)) g₂).symm'''),
 ('PNat.Coprime.gcd_mul_right_cancel','gcd_mul_right_cancel','(m : PNat) {n k : PNat} : pco k n → pgcd (pmul m k) n = pgcd m n','''fun h => Subtype.ext (Replay.arithmetic n.val m.val k.val (pgcd m n).val (pgcd (pmul m k) n).val (flipC ((creal k n).mpr h)) (flipG (greal m n)) (flipG (greal (pmul m k) n))).symm'''),
 ('PNat.Coprime.gcd_mul_left_cancel_right','gcd_mul_left_cancel_right','(m : PNat) {n k : PNat} : pco k m → pgcd m (pmul k n) = pgcd m n','''by
  intro h
  have g₂ : grel m.val (n.val*k.val) (pgcd m (pmul k n)).val := by
    rw [Nat.mul_comm n.val k.val]
    exact greal m (pmul k n)
  exact Subtype.ext (Replay.arithmetic m.val n.val k.val (pgcd m n).val (pgcd m (pmul k n)).val (flipC ((creal k m).mpr h)) (greal m n) g₂).symm'''),
 ('PNat.Coprime.gcd_mul_right_cancel_right','gcd_mul_right_cancel_right','(m : PNat) {n k : PNat} : pco k m → pgcd m (pmul n k) = pgcd m n','''fun h => Subtype.ext (Replay.arithmetic m.val n.val k.val (pgcd m n).val (pgcd m (pmul n k)).val (flipC ((creal k m).mpr h)) (greal m n) (greal m (pmul n k))).symm''')],
'pnat_coprime_mul':[
 ('PNat.Coprime.mul','coprime_mul','{k m n : PNat} : pco m k → pco n k → pco (pmul m n) k','fun mco nco => (creal (pmul m n) k).mp (Replay.arithmetic m.val n.val k.val ((creal m k).mpr mco) ((creal n k).mpr nco))'),
 ('PNat.Coprime.mul_right','coprime_mul_right','{k m n : PNat} : pco k m → pco k n → pco k (pmul m n)','fun mco nco => (creal k (pmul m n)).mp (flipC (Replay.arithmetic m.val n.val k.val (flipC ((creal k m).mpr mco)) (flipC ((creal k n).mpr nco))))')],
'pnat_factor_eq_gcd':[
 ('PNat.Coprime.factor_eq_gcd_left','factor_eq_gcd_left','{a b m n : PNat} (cop : pco m n) (am : pdvd a m) (bn : pdvd b n) : a = pgcd (pmul a b) m','Subtype.ext (Replay.arithmetic a.val b.val m.val n.val (pgcd (pmul a b) m).val ((creal m n).mpr cop) (toNDvd am) (toNDvd bn) (flipG (greal (pmul a b) m)))'),
 ('PNat.Coprime.factor_eq_gcd_right','factor_eq_gcd_right','{a b m n : PNat} (cop : pco m n) (am : pdvd a m) (bn : pdvd b n) : a = pgcd (pmul b a) m','''by
  have g : grel m.val (a.val*b.val) (pgcd (pmul b a) m).val := by
    rw [Nat.mul_comm a.val b.val]
    exact flipG (greal (pmul b a) m)
  exact Subtype.ext (Replay.arithmetic a.val b.val m.val n.val (pgcd (pmul b a) m).val ((creal m n).mpr cop) (toNDvd am) (toNDvd bn) g)'''),
 ('PNat.Coprime.factor_eq_gcd_left_right','factor_eq_gcd_left_right','{a b m n : PNat} (cop : pco m n) (am : pdvd a m) (bn : pdvd b n) : a = pgcd m (pmul a b)','Subtype.ext (Replay.arithmetic a.val b.val m.val n.val (pgcd m (pmul a b)).val ((creal m n).mpr cop) (toNDvd am) (toNDvd bn) (greal m (pmul a b)))'),
 ('PNat.Coprime.factor_eq_gcd_right_right','factor_eq_gcd_right_right','{a b m n : PNat} (cop : pco m n) (am : pdvd a m) (bn : pdvd b n) : a = pgcd m (pmul b a)','''by
  have g : grel m.val (a.val*b.val) (pgcd m (pmul b a)).val := by
    rw [Nat.mul_comm a.val b.val]
    exact greal m (pmul b a)
  exact Subtype.ext (Replay.arithmetic a.val b.val m.val n.val (pgcd m (pmul b a)).val ((creal m n).mpr cop) (toNDvd am) (toNDvd bn) g)''')],
}
helper=''
def write(path,text): path.write_text(text,encoding='utf8',newline='\n')
def audit(rows):
    entries=', '.join('(``'+name+', ``Peanlib.PNatGcdScope.'+alias+')' for name,alias,_,_ in rows)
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
    common=repo/'.work'/'pnat-gcd'/'common'
    common.mkdir(exist_ok=True,parents=True)
    run(['--root=.','-o',str(common/'GraphHost.olean'),'GraphHost.lean'],root,[],common/'graph-host.log')
    run(['--root=.','-o',str(common/'Bridge.olean'),'Bridge.lean'],root,[str(common),mlpath],common/'bridge.log')
    selected=sys.argv[1:]
    ledger=[]
    for suffix,rows in ports.items():
        if selected and suffix not in selected:continue
        d=root/'receipts'/suffix; e=d/'evidence.json'
        if not e.exists(): print('No PA receipt yet:',suffix,flush=True);continue
        build=repo/'.work'/'pnat-gcd'/suffix;build.mkdir(exist_ok=True,parents=True)
        alias='import Bridge\nimport Arithmetic\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.PNatGcdScope\nopen Peanlib.PNatGcdBridge\n'+helper+'\n'
        for name,aliasname,statement,proof in rows: alias+=f'theorem {aliasname} {statement} := {proof}\n\n'
        alias+='end Peanlib.PNatGcdScope\n\n'+audit(rows)
        fresh='import ScopeExact\n\n'+audit(rows)
        write(d/'ScopeExact.lean',alias);write(d/'CheckScopeImport.lean',fresh)
        try:
            run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],d,[],build/'replay.log')
            run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],d,[str(build)],build/'arithmetic.log')
            first=run(['--root=.','-o',str(build/'ScopeExact.olean'),'ScopeExact.lean'],d,[str(build),str(repo/'.work'/'pnat-gcd'/'common'),mlpath],build/'exact.log')
            second=run(['CheckScopeImport.lean'],d,[str(build),str(repo/'.work'/'pnat-gcd'/'common'),mlpath],build/'fresh.log')
            for name,al,_,_ in rows:
                if f'PA exact source type zero axioms: {name}' not in first or f'PA exact source type zero axioms: {name}' not in second:raise RuntimeError('Missing audit '+name)
                receipt=json.loads(e.read_text(encoding='utf8'))
                rel=lambda f:str(f.relative_to(repo)).replace('\\','/')
                ledger.append({'source':name,'sourceKind':'theorem','encodingRoute':'positive-natural-gcd-lcm-graph','arithmeticStatement':json.loads((d/'arithmetic.json').read_text(encoding='utf8'))['statement'],'bridge':'Peanlib.PNatGcdScope.'+al,'bridgeFile':rel(d/'ScopeExact.lean'),'bridgeSHA256':sha(d/'ScopeExact.lean'),'bridgeKernelChecked':True,'bridgeAxioms':[],'paCertificate':{'evidence_path':rel(e),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':{'theorem':'Peanlib.PNatGcdScope.'+al,'comparison_path':rel(d/'ScopeExact.lean'),'comparison_sha256':sha(d/'ScopeExact.lean'),'fresh_import_path':rel(d/'CheckScopeImport.lean'),'fresh_import_sha256':sha(d/'CheckScopeImport.lean'),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[]}}})
            print(suffix,':',len(rows),'exact ports checked',flush=True)
        except Exception as exc: print(suffix,'FAILED:',exc,flush=True)
    name='ledger.json' if not selected else 'ledger-'+'-'.join(selected)+'.json'
    write(root/name,json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':ledger},indent=2,ensure_ascii=False)+'\n')
    print('Exact checked:',len(ledger),flush=True)
if __name__=='__main__':main()