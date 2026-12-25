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
 ('ZMod.val_mul','val_mul','{n : Nat} (a b : ZMod n) : (zmul n a b).val = (a.val*b.val)%n','by\n  apply Replay.arithmetic (a.val*b.val) n _ _ _ (remRealize _ _)\n  exact Eq.mpr (congrArg (remRel (a.val*b.val) n) (allMulVal a b)) (remRealize _ _)'),
 ('ZMod.val_two_eq_two_mod','val_two_eq_two_mod','(n : Nat) : (zcast n 2).val = 2%n','by\n  apply Replay.arithmetic 2 n _ _ _ (remRealize 2 n)\n  rw [castVal]\n  exact remRealize 2 n'),
 ("ZMod.neg_val'",'neg_val_mod','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod n) : (zneg n a).val = (n-a.val)%n','by\n  apply Replay.arithmetic (n-a.val) n _ _ _ (remRealize _ _)\n  exact Eq.mpr (congrArg (remRel (n-a.val) n) (posNegVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)))) (remRealize _ _)')],
'zmod_ext_rem_small':[
 ('ZMod.natCast_rightInverse','natCast_rightInverse','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] : Function.RightInverse ZMod.val (zcast n)','fun a => (posCastVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))).mpr (Replay.arithmetic a.val n _ (remRealize _ _) (posVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))))'),
 ('ZMod.natCast_zmod_surjective','natCast_zmod_surjective','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] : Function.Surjective (zcast n)','fun a => ⟨a.val,(posCastVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))).mpr (Replay.arithmetic a.val n _ (remRealize _ _) (posVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))))⟩'),
 ('ZMod.val_eq_one','val_eq_one',': ∀ {n : Nat} (_ : 1 < n) (a : ZMod n), a.val = 1 ↔ a = zone n','by\n  intro n h a\n  have e := (oneVal n).trans (Replay.arithmetic 1 n _ (remRealize _ _) h)\n  exact ⟨fun j => (posValEq a (zone n) (Nat.lt_trans (Nat.succ_pos 0) h)).mp (j.trans e.symm),fun j => (congrArg (@ZMod.val n) j).trans e⟩'),
 ("ZMod.val_one''",'val_one_ne_one',': ∀ {n : Nat}, n ≠ 1 → (zone n).val = 1','by\n  intro n h\n  cases n with\n  | zero => rfl\n  | succ n =>\n    cases n with\n    | zero => exact False.elim (h rfl)\n    | succ n => exact (oneVal _).trans (Replay.arithmetic 1 _ _ (remRealize _ _) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))'),
 ('ZMod.val_ofNat_of_lt','val_ofNat_of_lt','{n a : Nat} [a.AtLeastTwo] (han : a < n) : (zcast n a).val = a','(castVal n a).trans (Replay.arithmetic a n _ (remRealize _ _) han)'),
 ('ZMod.val_cast_eq_val_of_lt','val_cast_eq_val_of_lt','{m n : Nat} [hm : @NeZero Nat ⟨0⟩ m] {a : ZMod m} (h : a.val < n) : (zcastTo m n a).val = a.val','(congrArg (@ZMod.val n) (posCastTo a (posOfNe (@NeZero.ne Nat ⟨0⟩ m hm)))).trans ((castVal n a.val).trans (Replay.arithmetic a.val n _ (remRealize _ _) h))')],
'zmod_ext_rem_eq_iff_lt':[
 ('ZMod.val_mul_iff_lt','val_mul_iff_lt','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a b : ZMod n) : (zmul n a b).val = a.val*b.val ↔ a.val*b.val<n','by\n  have e := allMulVal a b\n  exact ⟨fun h => (Replay.arithmetic _ n _ (remRealize _ _) (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))).mp (e.symm.trans h),fun h => e.trans ((Replay.arithmetic _ n _ (remRealize _ _) (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))).mpr h)⟩')],
'zmod_ext_neg':[
 ('ZMod.neg_val','neg_val','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod n) : (zneg n a).val = if a = zzero n then 0 else n-a.val','by\n  have p := posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)\n  have e := posNegVal a p\n  have z := posZeroVal p\n  have h := Replay.arithmetic n a.val (n-a.val) _ (posVal a p) (subRealize n a.val) (remRealize _ _)\n  by_cases he : a = zzero n\n  · rw [if_pos he]\n    exact e.trans (h.1 ((congrArg (@ZMod.val n) he).trans z))\n  · rw [if_neg he]\n    exact e.trans (h.2 (fun t => he ((posValEq a (zzero n) p).mp (t.trans z.symm))))'),
 ('ZMod.val_neg_of_ne_zero','val_neg_of_ne_zero','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod n) [ha : @NeZero (ZMod n) ⟨zzero n⟩ a] : (zneg n a).val = n-a.val','by\n  have p := posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)\n  have h := Replay.arithmetic n a.val (n-a.val) _ (posVal a p) (subRealize n a.val) (remRealize _ _)\n  exact (posNegVal a p).trans (h.2 (fun t => (@NeZero.ne (ZMod n) ⟨zzero n⟩ a ha) ((posValEq a (zzero n) p).mp (t.trans (posZeroVal p).symm))))')],
'zmod_ext_carry':[
 ('ZMod.val_add_of_le','val_add_of_le','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] {a b : ZMod n} (h : n ≤ a.val+b.val) : (zadd n a b).val = a.val+b.val-n','by\n  have p := posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)\n  exact (posAddVal a b p).trans (Replay.arithmetic n a.val b.val _ _ (posVal a p) (posVal b p) h (subRealize _ _) (remRealize _ _))'),
 ('ZMod.val_add_val_of_le','val_add_val_of_le','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] {a b : ZMod n} (h : n ≤ a.val+b.val) : a.val+b.val = (zadd n a b).val+n','by\n  have p := posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)\n  have e := (posAddVal a b p).trans (Replay.arithmetic n a.val b.val _ _ (posVal a p) (posVal b p) h (subRealize _ _) (remRealize _ _))\n  exact ((subRealize _ _).1 h).symm.trans ((congrArg (n + ·) e.symm).trans (Nat.add_comm _ _))')],
'zmod_ext_sub':[
 ('ZMod.val_sub','val_sub','{n : Nat} [hn : @NeZero Nat ⟨0⟩ n] {a b : ZMod n} (h : b.val ≤ a.val) : (zsub n a b).val = a.val-b.val','by\n  have p := posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)\n  exact (posSubVal a b p).trans (Replay.arithmetic n a.val b.val _ _ _ (posVal a p) (posVal b p) h (subRealize n b.val) (subRealize a.val b.val) (remRealize _ _))')],
'remainder_le':[
 ('ZMod.val_cast_zmod_lt','val_cast_zmod_lt','{m : Nat} [hm : @NeZero Nat ⟨0⟩ m] (n : Nat) [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod m) : (zcastTo m n a).val < m','by\n  have p := posOfNe (@NeZero.ne Nat ⟨0⟩ m hm)\n  have e := (congrArg (@ZMod.val n) (posCastTo a p)).trans (castVal n a.val)\n  exact Eq.mpr (congrArg (· < m) e) (Nat.lt_of_le_of_lt (Replay.arithmetic a.val n _ (remRealize _ _)) (posVal a p))')]
}
helper=''
def write(path,text): path.write_text(text,encoding='utf8',newline='\n')
def audit(rows):
    entries=', '.join('(``'+name+', ``Peanlib.ZModExtScope.'+alias+')' for name,alias,_,_ in rows)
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
    run(['--root=.','-o',str(common/'ZModBridge.olean'),'ZModBridge.lean'],repo/'survey'/'zmod',[str(previous),mlpath],common/'bridge.log')
    base=repo/'.work'/'zmod'/'common'
    ext=repo/'.work'/'zmod-ext'/'common'; ext.mkdir(exist_ok=True,parents=True)
    run(['--root=.','-o',str(ext/'ZModExtBridge.olean'),'ZModExtBridge.lean'],root,[str(base),str(previous),mlpath],ext/'bridge.log')
    selected=sys.argv[1:]
    ledger=[]
    for suffix,rows in ports.items():
        if selected and suffix not in selected:continue
        d=root/'receipts'/suffix; e=d/'evidence.json'
        if not e.exists(): print('No PA receipt yet:',suffix,flush=True);continue
        build=repo/'.work'/'zmod-ext'/suffix;build.mkdir(exist_ok=True,parents=True)
        alias='import ZModExtBridge\nimport Arithmetic\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.ZModExtScope\nopen Peanlib.ZModBridge Peanlib.ZModExtBridge\n'+helper+'\n'
        types={}
        for name,aliasname,statement,proof in rows:
            typ,decl=explicit_alias(aliasname,statement,proof); types[name]=typ; alias+=decl
        alias+='end Peanlib.ZModExtScope\n\n'+audit(rows)
        fresh='import ScopeExact\n\n'+audit(rows)+'\n'+'\n'.join('#print axioms Peanlib.ZModExtScope.'+alias for _,alias,_,_ in rows)+'\n'
        write(d/'ScopeExact.lean',alias);write(d/'CheckScopeImport.lean',fresh)
        try:
            if not (os.environ.get('REUSE_CHECKED_REPLAY') and (build/'Replay.olean').exists() and (build/'Arithmetic.olean').exists()):
                run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],d,[],build/'replay.log')
                run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],d,[str(build)],build/'arithmetic.log')
            first=run(['--root=.','-o',str(build/'ScopeExact.olean'),'ScopeExact.lean'],d,[str(build),str(ext),str(repo/'.work'/'zmod'/'common'),str(repo/'.work'/'pnat-gcd'/'common'),mlpath],build/'exact.log')
            second=run(['CheckScopeImport.lean'],d,[str(build),str(ext),str(repo/'.work'/'zmod'/'common'),str(repo/'.work'/'pnat-gcd'/'common'),mlpath],build/'fresh.log')
            group=d/'GroupedImport.log'; write(group,second)
            for name,al,statement,_ in rows:
                if f'PA exact source type zero axioms: {name}' not in first or f'PA exact source type zero axioms: {name}' not in second:raise RuntimeError('Missing audit '+name)
                receipt=json.loads(e.read_text(encoding='utf8'))
                rel=lambda f:str(f.relative_to(repo)).replace('\\','/')
                ledger.append({'source':name,'sourceKind':'theorem','encodingRoute':'zmod-full-modulus-subtraction-cast-graph','arithmeticStatement':json.loads((d/'arithmetic.json').read_text(encoding='utf8'))['statement'],'bridge':'Peanlib.ZModExtScope.'+al,'bridgeFile':rel(d/'ScopeExact.lean'),'bridgeSHA256':sha(d/'ScopeExact.lean'),'bridgeKernelChecked':True,'bridgeAxioms':[],'paCertificate':{'evidence_path':rel(e),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':{'theorem':'Peanlib.ZModExtScope.'+al,'comparison_path':rel(d/'ScopeExact.lean'),'comparison_sha256':sha(d/'ScopeExact.lean'),'fresh_import_path':rel(d/'CheckScopeImport.lean'),'fresh_import_sha256':sha(d/'CheckScopeImport.lean'),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[]}}})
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
        entry['bridgeDependencies']=[{'path':str(p.relative_to(repo)).replace(chr(92),'/'),'sha256':sha(p),'axioms':[]} for p in [root/'ZModExtBridge.lean',repo/'survey'/'zmod'/'ZModBridge.lean',repo/'survey'/'pnat-gcd'/'GraphHost.lean']]
    name='ledger.json' if not selected else 'ledger-'+'-'.join(selected)+'.json'
    write(root/name,json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':ledger},indent=2,ensure_ascii=False)+'\n')
    print('Exact checked:',len(ledger),flush=True)
if __name__=='__main__':main()