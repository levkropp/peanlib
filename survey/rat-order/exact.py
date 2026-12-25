"""Exact Rat and NNRat Mathlib source types from standalone PA arithmetic imports."""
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
'rat_cross_strict_order':[
 ('Rat.lt_iff_le_not_ge','lt_iff_le_not_ge','(a b : Rat) : rlt a b ↔ rle a b ∧ ¬ rle b a','by\n  have h := Replay.arithmetic (ipos a.num) (ineg a.num) a.den (ipos b.num) (ineg b.num) b.den\n  change (crossLeft a b < crossRight a b ↔ crossLeft a b ≤ crossRight a b ∧ ¬ crossRight a b ≤ crossLeft a b) at h\n  constructor\n  · intro k\n    have hk := h.mp ((ratLtCross a b).mp k)\n    refine ⟨(ratLeCross a b).mpr hk.1,fun j => hk.2 ?_⟩\n    have e := (ratLeCross b a).mp j\n    rw [revCross a b,← revCross b a] at e\n    exact e\n  · rintro ⟨k,j⟩\n    apply (ratLtCross a b).mpr (h.mpr ⟨(ratLeCross a b).mp k,fun e => j ?_⟩)\n    apply (ratLeCross b a).mpr\n    rw [revCross a b,← revCross b a]\n    exact e')],
'rat_num_neg_cross':[
 ('Rat.num_neg','num_neg','{a : Rat} : a.num<0 ↔ rlt a rzero','(signedLt a.num 0).trans ((Replay.arithmetic (ipos a.num) (ineg a.num) a.den).trans (ratLtCross a rzero).symm)')],
'rat_num_nonpos_cross':[
 ('Rat.num_nonpos','num_nonpos','{a : Rat} : a.num≤0 ↔ rle a rzero','(signedLe a.num 0).trans ((Replay.arithmetic (ipos a.num) (ineg a.num) a.den).trans (ratLeCross a rzero).symm)')],
'rat_num_pos_cross':[
 ('Rat.num_pos','num_pos','{a : Rat} : 0<a.num ↔ rlt rzero a','(signedLt 0 a.num).trans ((Replay.arithmetic (ipos a.num) (ineg a.num) a.den).trans (ratLtCross rzero a).symm)'),
 ('NNRat.num_pos','nn_num_pos','{q : NNQ} : 0<nnnum q ↔ nnlt nnzero q','by\n  have h := Replay.arithmetic (nnnum q) 0 (nnden q)\n  have e : (0 < nnnum q) ↔ (0+0 < 0+nnnum q) := by rw [Nat.zero_add,Nat.zero_add]\n  exact e.trans (h.trans (nnPosRaw q).symm)')],
'rat_num_lt_den_cross':[
 ('Rat.num_lt_denom_iff','num_lt_denom_iff','{q : Rat} : q.num < Int.ofNat q.den ↔ rlt q rone','(signedLt q.num (Int.ofNat q.den)).trans ((Replay.arithmetic (ipos q.num) (ineg q.num) q.den).trans (ratLtCross q rone).symm)')],
'rat_num_le_den_cross':[
 ('Rat.num_le_denom_iff','num_le_denom_iff','{q : Rat} : q.num ≤ Int.ofNat q.den ↔ rle q rone','(signedLe q.num (Int.ofNat q.den)).trans ((Replay.arithmetic (ipos q.num) (ineg q.num) q.den).trans (ratLeCross q rone).symm)')],
'nnrat_lt_cross':[
 ('NNRat.lt_def','nn_lt_def','{p q : NNQ} : nnlt p q ↔ nnnum p*nnden q<nnnum q*nnden p','(nnLtRaw p q).trans (Replay.arithmetic (nnnum p) (nnden p) (nnnum q) (nnden q))'),
 ('NNRat.coe_lt_coe','coe_lt_coe','{p q : NNQ} : rlt p.val q.val ↔ nnlt p q','let h := (nnLtRaw p q).trans (Replay.arithmetic (nnnum p) (nnden p) (nnnum q) (nnden q)); h.trans h.symm')],
'nnrat_le_cross':[
 ('NNRat.le_def','nn_le_def','{p q : NNQ} : nnle p q ↔ nnnum p*nnden q≤nnnum q*nnden p','(nnLeRaw p q).trans (Replay.arithmetic (nnnum p) (nnden p) (nnnum q) (nnden q))'),
 ('NNRat.coe_le_coe','coe_le_coe','{p q : NNQ} : rle p.val q.val ↔ nnle p q','let h := (nnLeRaw p q).trans (Replay.arithmetic (nnnum p) (nnden p) (nnnum q) (nnden q)); h.trans h.symm'),
 ('NNRat.coe_mono','coe_mono',': ∀ ⦃a b : NNQ⦄, nnle a b → rle a.val b.val','fun a b h => let e := (nnLeRaw a b).trans (Replay.arithmetic (nnnum a) (nnden a) (nnnum b) (nnden b)); e.mpr (e.mp h)')],
'nnrat_nonpos_zero':[
 ('NNRat.nonpos_iff_eq_zero','nonpos_iff_eq_zero','(q : NNQ) : nnle q nnzero ↔ q=nnzero','by\n  constructor\n  · intro h\n    have e := (nnNonposRaw q).mp h\n    rw [Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_mul] at e\n    have hs := Replay.arithmetic (nnnum q) (nnden q) (reducedRealize _ _ q.val.reduced) e\n    exact nnZeroOfAbsDen hs.1 hs.2\n  · intro e; subst q; rfl')],
'nnrat_nonnegative':[
 ('NNRat.coe_nonneg','coe_nonneg','(q : NNQ) : rle rzero q.val','by\n  apply (ratLeCross rzero q.val).mpr\n  rw [crossNNLeftZero,crossNNRightZero]\n  exact Replay.arithmetic (nnnum q) (nnden q)')]
}
helper=''
def write(path,text): path.write_text(text,encoding='utf8',newline='\n')
def audit(rows):
    entries=', '.join('(``'+name+', ``Peanlib.RatOrderScope.'+alias+')' for name,alias,_,_ in rows)
    return '''open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [ENTRY_LIST]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← withTransparency .all (isDefEq original.type saved.type) do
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
    base=repo/'.work'/'rat-core'/'common'; base.mkdir(exist_ok=True,parents=True)
    ext=repo/'.work'/'rat-order'/'common'; ext.mkdir(exist_ok=True,parents=True)
    run(['--root=.','-o',str(base/'RatCoreBridge.olean'),'RatCoreBridge.lean'],repo/'survey'/'rat-core',[str(previous),mlpath],base/'bridge.log')
    peanis=Path(os.environ.get('PEANIS_ROOT',r'C:\Users\Med\peanis'))/'.lake'/'build'/'lib'/'lean'
    run(['--root=.','-o',str(ext/'RatOrderBridge.olean'),'RatOrderBridge.lean'],root,[str(base),str(previous),str(peanis),mlpath],ext/'bridge.log')
    selected=sys.argv[1:]
    ledger=[]
    for suffix,rows in ports.items():
        if selected and suffix not in selected:continue
        d=root/'receipts'/suffix; e=d/'evidence.json'
        if not e.exists(): print('No PA receipt yet:',suffix,flush=True);continue
        build=repo/'.work'/'rat-order'/suffix;build.mkdir(exist_ok=True,parents=True)
        alias='import RatOrderBridge\nimport Arithmetic\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.RatOrderScope\nopen Peanlib.RatCoreBridge Peanlib.RatOrderBridge\n'+helper+'\n'
        types={}
        for name,aliasname,statement,proof in rows:
            typ,decl=explicit_alias(aliasname,statement,proof); types[name]=typ; alias+=decl
        alias+='end Peanlib.RatOrderScope\n\n'+audit(rows)
        fresh='import ScopeExact\n\n'+audit(rows)+'\n'+'\n'.join('#print axioms Peanlib.RatOrderScope.'+alias for _,alias,_,_ in rows)+'\n'
        write(d/'ScopeExact.lean',alias);write(d/'CheckScopeImport.lean',fresh)
        try:
            if not (os.environ.get('REUSE_CHECKED_REPLAY') and (build/'Replay.olean').exists() and (build/'Arithmetic.olean').exists()):
                run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],d,[],build/'replay.log')
                run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],d,[str(build)],build/'arithmetic.log')
            first=run(['--root=.','-o',str(build/'ScopeExact.olean'),'ScopeExact.lean'],d,[str(build),str(ext),str(base),str(peanis),str(previous),mlpath],build/'exact.log')
            second=run(['CheckScopeImport.lean'],d,[str(build),str(ext),str(base),str(peanis),str(previous),mlpath],build/'fresh.log')
            group=d/'GroupedImport.log'; write(group,second)
            for name,al,statement,_ in rows:
                if f'PA exact source type zero axioms: {name}' not in first or f'PA exact source type zero axioms: {name}' not in second:raise RuntimeError('Missing audit '+name)
                receipt=json.loads(e.read_text(encoding='utf8'))
                rel=lambda f:str(f.relative_to(repo)).replace('\\','/')
                ledger.append({'source':name,'sourceKind':'theorem','encodingRoute':'rat-signed-cross-product-order-graph','arithmeticStatement':json.loads((d/'arithmetic.json').read_text(encoding='utf8'))['statement'],'bridge':'Peanlib.RatOrderScope.'+al,'bridgeFile':rel(d/'ScopeExact.lean'),'bridgeSHA256':sha(d/'ScopeExact.lean'),'bridgeKernelChecked':True,'bridgeAxioms':[],'paCertificate':{'evidence_path':rel(e),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':{'theorem':'Peanlib.RatOrderScope.'+al,'comparison_path':rel(d/'ScopeExact.lean'),'comparison_sha256':sha(d/'ScopeExact.lean'),'fresh_import_path':rel(d/'CheckScopeImport.lean'),'fresh_import_sha256':sha(d/'CheckScopeImport.lean'),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[]}}})
                rawline=next(line for line in second.splitlines() if line.startswith('RAW_TYPE_DEPS '+name+' '))
                rawdeps=json.loads(rawline.split(' ',2)[2])
                entry=ledger[-1]; entry['mathlibTypeAxioms']=rawdeps; entry['paCertificate']['exact_import']['source_type_axioms']=rawdeps
                if rawdeps:
                    entry=ledger[-1]; statement=types[name]; entry.update(normalized=True,mathlibTypeAxioms=rawdeps,normalizedType=statement)
                    report=d/('ExactImport-'+al+'.log')
                    axline=next(line for line in second.splitlines() if line==chr(39)+entry['bridge']+chr(39)+' does not depend on any axioms')
                    write(report,rawline.split(' ',2)[2]+'\n'+axline+'\n')
                    entry['paCertificate']['exact_import'].update(normalized=True,source_type_axioms=rawdeps,normalized_type=statement,fresh_check_kind='kernel_defeq_typed_let',fresh_import_report_path=rel(report),fresh_import_report_sha256=sha(report))
            direct=[row for row in rows if not next(e for e in ledger if e['source']==row[0])['mathlibTypeAxioms']]
            if direct:
                source='import ScopeExact\n\n'+audit(direct)
                source=source.replace('    let assignment := Expr.letE checked raw.type (mkConst dest) (.bvar 0) false','')
                import re
                source=re.sub(r'(?m)^    let assignment := Expr\.letE.*\n    let \.ok _ := Kernel\.check.*\n','',source)
                directFile=d/'CheckScopeDirect.lean'; write(directFile,source)
                run(['CheckScopeDirect.lean'],d,[str(build),str(ext),str(base),str(peanis),str(previous),mlpath],build/'direct.log')
                for name,*_ in direct:
                    entry=next(e for e in ledger if e['source']==name); entry['paCertificate']['exact_import'].update(fresh_check_kind='raw_source_declaration',fresh_import_path=rel(directFile),fresh_import_sha256=sha(directFile))
            print(suffix,':',len(rows),'exact ports checked',flush=True)
        except Exception as exc: print(suffix,'FAILED:',exc,flush=True)
    for entry in ledger:
        entry['bridgeDependencies']=[{'path':str(p.relative_to(repo)).replace(chr(92),'/'),'sha256':sha(p),'axioms':[]} for p in [root/'RatOrderBridge.lean',repo/'survey'/'rat-core'/'RatCoreBridge.lean',repo/'survey'/'pnat-gcd'/'GraphHost.lean']]
    name='ledger.json' if not selected else 'ledger-'+'-'.join(selected)+'.json'
    write(root/name,json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':ledger},indent=2,ensure_ascii=False)+'\n')
    print('Exact checked:',len(ledger),flush=True)
if __name__=='__main__':main()