"""Exact ZMod Mathlib source types from standalone PA arithmetic imports."""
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
'remainder_unique':[
 ('ZMod.val_natCast','val_natCast','(n a : Nat) : (zcast n a).val = a % n','by\n  apply Replay.arithmetic a n _ _ _ (remRealize a n)\n  rw [castVal]\n  exact remRealize a n'),
 ('ZMod.val_one_eq_one_mod','val_one_eq_one_mod','(n : Nat) : (zone n).val = 1 % n','by\n  apply Replay.arithmetic 1 n _ _ _ (remRealize 1 n)\n  rw [oneVal]\n  exact remRealize 1 n'),
 ('ZMod.val_add','val_add','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a b : ZMod n) : (zadd n a b).val = (a.val+b.val)%n','by\n  apply Replay.arithmetic (a.val+b.val) n _ _ _ (remRealize _ _)\n  exact Eq.mpr (congrArg (remRel (a.val+b.val) n) (posAddVal a b (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)))) (remRealize _ _)')],
'remainder_zero':[
 ('ZMod.val_zero','val_zero',': ∀ {n : Nat}, (zzero n).val = 0','by\n  intro n\n  have h := Replay.arithmetic n (0%n) (remRealize 0 n)\n  cases n with\n  | zero => exact h\n  | succ n => exact h')],
'remainder_le':[
 ('ZMod.val_mul_le','val_mul_le','{n : Nat} (a b : ZMod n) : (zmul n a b).val ≤ a.val*b.val','by\n  cases n with\n  | zero =>\n    change (Int.mul a b).natAbs ≤ a.natAbs*b.natAbs\n    exact Nat.le_of_eq (absMul a b)\n  | succ n => exact Replay.arithmetic (a.val*b.val) n.succ _ (remRealize _ _)')],
'remainder_eq_zero_iff_dvd':[
 ('ZMod.natCast_eq_zero_iff','natCast_eq_zero_iff','(a b : Nat) : zcast b a = zzero b ↔ b ∣ a','(castZero (n := b) (a := a)).trans ((Replay.arithmetic a b (a%b) (remRealize a b)).trans (Peanlib.Compare.dvdIff b a))'),
 ('ZMod.natCast_self','natCast_self','(n : Nat) : zcast n n = zzero n','(castZero (n := n) (a := n)).mpr ((Replay.arithmetic n n (n%n) (remRealize n n)).mpr ⟨1,Nat.mul_one n⟩)'),
 ],
'zmod_rem_bound':[
 ('ZMod.val_lt','val_lt','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod n) : a.val < n','by\n  have h := posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)\n  cases n with\n  | zero => exact False.elim (Nat.not_lt_zero _ h)\n  | succ n => exact Replay.arithmetic a.val n.succ a.val ⟨fun e => False.elim (Nat.noConfusion e),fun _ => ⟨a.isLt,0,by rw [Nat.mul_zero,Nat.zero_add]⟩⟩ h')],
'zmod_rem_small':[
 ('ZMod.val_natCast_of_lt','val_natCast_of_lt','{n a : Nat} (h : a < n) : (zcast n a).val = a','by\n  rw [castVal]\n  exact Replay.arithmetic a n _ (remRealize a n) h'),
 ('ZMod.val_cast_of_lt','val_cast_of_lt','{n a : Nat} (h : a < n) : (zcast n a).val = a','by\n  rw [castVal]\n  exact Replay.arithmetic a n _ (remRealize a n) h'),
 ('ZMod.natCast_zmod_val','natCast_zmod_val','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod n) : zcast n a.val = a','(posCastVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))).mpr (Replay.arithmetic a.val n _ (remRealize _ _) (posVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))))'),
 ('ZMod.val_add_of_lt','val_add_of_lt','{n : Nat} {a b : ZMod n} (h : a.val+b.val < n) : (zadd n a b).val = a.val+b.val','(posAddVal a b (Nat.lt_of_le_of_lt (Nat.zero_le _) h)).trans (Replay.arithmetic _ n _ (remRealize _ _) h)'),
 ('ZMod.val_mul_of_lt','val_mul_of_lt','{n : Nat} {a b : ZMod n} (h : a.val*b.val < n) : (zmul n a b).val = a.val*b.val','(posMulVal a b (Nat.lt_of_le_of_lt (Nat.zero_le _) h)).trans (Replay.arithmetic _ n _ (remRealize _ _) h)'),
 ('ZMod.val_one','val_one','(n : Nat) [Fact (1 < n)] : (zone n).val = 1','(oneVal n).trans (Replay.arithmetic 1 n _ (remRealize _ _) (Fact.out (p := 1 < n)))')],
'zmod_rem_idem':[
 ('ZMod.natCast_mod','natCast_mod','(a n : Nat) : zcast n (a%n) = zcast n a','(castEq (n := n) (a := a%n) (b := a)).mpr (Replay.arithmetic a n _ _ (remRealize a n) (remRealize (a%n) n))')],
'zmod_bound_le':[
 ('ZMod.val_le','val_le','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod n) : a.val ≤ n','Replay.arithmetic a.val n (posVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)))')]
}
helper=''
def write(path,text): path.write_text(text,encoding='utf8',newline='\n')
def audit(rows):
    entries=', '.join('(``'+name+', ``Peanlib.ZModScope.'+alias+')' for name,alias,_,_ in rows)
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
    let env ← getEnv
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? dest | throwError "proof missing"
    if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
    unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
    let assignment := Expr.letE `checked raw.type (mkConst dest) (.bvar 0) false
    let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
    IO.println s!"RAW_TYPE_DEPS {source} {(toJson rawDeps).compress}"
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

def explicit_alias(name,statement,proof):
    # Bind exactly the original declaration's explicit, implicit and instance arguments.
    # The statement is kept as a single explicit Pi type to make the normalized type
    # an auditable string rather than an inferred declaration header.
    if statement.startswith(':'):
        typ=statement[1:].strip()
        return typ, f'theorem {name} : {typ} := {proof}\n\n'
    import re
    stack=[]; split=None
    for i,c in enumerate(statement):
        if c in '({[': stack.append(c)
        elif c in ')}]': stack.pop()
        elif c==':' and not stack: split=i;break
    if split is None: raise RuntimeError('unrecognized theorem signature '+statement)
    prefix=statement[:split].strip(); result=statement[split+1:].strip()
    names=[]; start=0; stack=[]
    for i,c in enumerate(prefix):
        if c in '({[':
            if not stack:start=i
            stack.append(c)
        elif c in ')}]':
            stack.pop()
            if not stack:
                binder=prefix[start+1:i]
                if ':' in binder and not binder.startswith('Fact ('):
                    # Binders in these files are annotated and can contain nested colons
                    # only in the type. The leftmost colon separates all binder names.
                    names.extend(binder.split(':',1)[0].split())
                else: names.append('inst_'+str(len(names)))
    typ='∀ '+prefix+', '+result
    proof='\n'.join('    '+line for line in proof.splitlines())
    return typ, f'theorem {name} : {typ} := by\n  intro {" ".join(names)}\n  exact\n{proof}\n\n'

def main():
    previous=repo/'.work'/'pnat-gcd'/'common'; previous.mkdir(exist_ok=True,parents=True)
    prevsource=repo/'survey'/'pnat-gcd'
    run(['--root=.','-o',str(previous/'GraphHost.olean'),'GraphHost.lean'],prevsource,[],previous/'graph-host.log')
    run(['--root=.','-o',str(previous/'Bridge.olean'),'Bridge.lean'],prevsource,[str(previous),mlpath],previous/'bridge.log')
    common=repo/'.work'/'zmod'/'common'; common.mkdir(exist_ok=True,parents=True)
    run(['--root=.','-o',str(common/'ZModBridge.olean'),'ZModBridge.lean'],root,[str(previous),mlpath],common/'bridge.log')
    selected=sys.argv[1:]
    ledger=[]
    for suffix,rows in ports.items():
        if selected and suffix not in selected:continue
        d=root/'receipts'/suffix; e=d/'evidence.json'
        if not e.exists(): print('No PA receipt yet:',suffix,flush=True);continue
        build=repo/'.work'/'zmod'/suffix;build.mkdir(exist_ok=True,parents=True)
        alias='import ZModBridge\nimport Arithmetic\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.ZModScope\nopen Peanlib.ZModBridge\n'+helper+'\n'
        types={}
        for name,aliasname,statement,proof in rows:
            typ,decl=explicit_alias(aliasname,statement,proof); types[name]=typ; alias+=decl
        alias+='end Peanlib.ZModScope\n\n'+audit(rows)
        fresh='import ScopeExact\n\n'+audit(rows)+'\n'+'\n'.join('#print axioms Peanlib.ZModScope.'+alias for _,alias,_,_ in rows)+'\n'
        write(d/'ScopeExact.lean',alias);write(d/'CheckScopeImport.lean',fresh)
        try:
            if not (os.environ.get('REUSE_CHECKED_REPLAY') and (build/'Replay.olean').exists() and (build/'Arithmetic.olean').exists()):
                run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],d,[],build/'replay.log')
                run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],d,[str(build)],build/'arithmetic.log')
            first=run(['--root=.','-o',str(build/'ScopeExact.olean'),'ScopeExact.lean'],d,[str(build),str(repo/'.work'/'zmod'/'common'),str(repo/'.work'/'pnat-gcd'/'common'),mlpath],build/'exact.log')
            second=run(['CheckScopeImport.lean'],d,[str(build),str(repo/'.work'/'zmod'/'common'),str(repo/'.work'/'pnat-gcd'/'common'),mlpath],build/'fresh.log')
            group=d/'GroupedImport.log'; write(group,second)
            for name,al,statement,_ in rows:
                if f'PA exact source type zero axioms: {name}' not in first or f'PA exact source type zero axioms: {name}' not in second:raise RuntimeError('Missing audit '+name)
                receipt=json.loads(e.read_text(encoding='utf8'))
                rel=lambda f:str(f.relative_to(repo)).replace('\\','/')
                ledger.append({'source':name,'sourceKind':'theorem','encodingRoute':'zmod-full-modulus-residue-graph','arithmeticStatement':json.loads((d/'arithmetic.json').read_text(encoding='utf8'))['statement'],'bridge':'Peanlib.ZModScope.'+al,'bridgeFile':rel(d/'ScopeExact.lean'),'bridgeSHA256':sha(d/'ScopeExact.lean'),'bridgeKernelChecked':True,'bridgeAxioms':[],'paCertificate':{'evidence_path':rel(e),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':{'theorem':'Peanlib.ZModScope.'+al,'comparison_path':rel(d/'ScopeExact.lean'),'comparison_sha256':sha(d/'ScopeExact.lean'),'fresh_import_path':rel(d/'CheckScopeImport.lean'),'fresh_import_sha256':sha(d/'CheckScopeImport.lean'),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[]}}})
                rawline=next(line for line in second.splitlines() if line.startswith('RAW_TYPE_DEPS '+name+' '))
                rawdeps=json.loads(rawline.split(' ',2)[2])
                if rawdeps:
                    entry=ledger[-1]; statement=types[name]; entry.update(normalized=True,mathlibTypeAxioms=rawdeps,normalizedType=statement)
                    report=d/('ExactImport-'+al+'.log')
                    axline=next(line for line in second.splitlines() if line==chr(39)+entry['bridge']+chr(39)+' does not depend on any axioms')
                    write(report,rawline.split(' ',2)[2]+'\n'+axline+'\n')
                    entry['paCertificate']['exact_import'].update(normalized=True,source_type_axioms=rawdeps,normalized_type=statement,fresh_check_kind='kernel_defeq_typed_let',fresh_import_report_path=rel(report),fresh_import_report_sha256=sha(report))
            print(suffix,':',len(rows),'exact ports checked',flush=True)
        except Exception as exc: print(suffix,'FAILED:',exc,flush=True)
    for entry in ledger:
        entry['bridgeDependencies']=[{'path':str(p.relative_to(repo)).replace(chr(92),'/'),'sha256':sha(p),'axioms':[]} for p in [root/'ZModBridge.lean',repo/'survey'/'pnat-gcd'/'GraphHost.lean']]
    name='ledger.json' if not selected else 'ledger-'+'-'.join(selected)+'.json'
    write(root/name,json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':ledger},indent=2,ensure_ascii=False)+'\n')
    print('Exact checked:',len(ledger),flush=True)
if __name__=='__main__':main()