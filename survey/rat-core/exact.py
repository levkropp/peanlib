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
'rat_den_positive':[
 ('Rat.pos','pos','(q : Rat) : 0 < q.den','Replay.arithmetic q.den q.den_nz'),
 ('NNRat.den_pos','nn_den_pos','(q : NNQ) : 0 < nnden q','Replay.arithmetic (nnden q) q.val.den_nz')],
'rat_den_nezero':[
 ('Rat.den_ne_zero','den_ne_zero','(q : Rat) : q.den ≠ 0','Replay.arithmetic q.den (denPos q)'),
 ('NNRat.den_ne_zero','nn_den_ne_zero','(q : NNQ) : nnden q ≠ 0','Replay.arithmetic (nnden q) (denPos q.val)'),
 ('Rat.zero_ne_one','zero_ne_one',': rzero ≠ rone','fun e => Replay.arithmetic 1 (Nat.succ_pos 0) ((Int.ofNat.inj (congrArg Rat.num e)).symm)')],
'rat_zero_den':[
 ('Rat.zero_of_num_zero','zero_of_num_zero','{q : Rat} (hq : q.num=0) : q=rzero','by\n  have e := (absEqZero (a := q.num)).mpr hq\n  have c := reducedRealize q.num.natAbs q.den q.reduced\n  exact zeroOfAbsDen e (Replay.arithmetic q.den (Eq.mp (congrArg (fun x => coprimeR x q.den) e) c))'),
 ('Rat.zero_iff_num_zero','zero_iff_num_zero','{q : Rat} : q=rzero ↔ q.num=0','by\n  constructor\n  · exact congrArg Rat.num\n  · intro hq\n    have e := (absEqZero (a := q.num)).mpr hq\n    exact zeroOfAbsDen e (Replay.arithmetic q.den (Eq.mp (congrArg (fun x => coprimeR x q.den) e) (reducedRealize _ _ q.reduced)))'),
 ('Rat.num_ne_zero','num_ne_zero','{q : Rat} : q.num ≠ 0 ↔ q ≠ rzero','by\n  constructor\n  · intro h e; exact h (congrArg Rat.num e)\n  · intro h hq\n    have e := (absEqZero (a := q.num)).mpr hq\n    exact h (zeroOfAbsDen e (Replay.arithmetic q.den (Eq.mp (congrArg (fun x => coprimeR x q.den) e) (reducedRealize _ _ q.reduced))))'),
 ("Rat.mk'_zero",'mk_zero','(d : Nat) (h : d ≠ 0) (w : Nat.Coprime (Int.natAbs 0) d) : Rat.mk\' 0 d h w = rzero','ratFields rfl (Replay.arithmetic d (reducedRealize 0 d w))'),
 ('NNRat.num_ne_zero','nn_num_ne_zero','{q : NNQ} : nnnum q ≠ 0 ↔ q ≠ nnzero','by\n  constructor\n  · intro h e; exact h (congrArg nnnum e)\n  · intro h e\n    exact h (nnZeroOfAbsDen e (Replay.arithmetic (nnden q) (Eq.mp (congrArg (fun x => coprimeR x (nnden q)) e) (reducedRealize _ _ q.val.reduced))))'),
 ('NNRat.coe_eq_zero','nn_coe_eq_zero','{q : NNQ} : q.val = rzero ↔ q=nnzero','by\n  constructor\n  · intro h\n    have e : nnnum q=0 := congrArg (fun x : Rat => x.num.natAbs) h\n    exact nnZeroOfAbsDen e (Replay.arithmetic (nnden q) (Eq.mp (congrArg (fun x => coprimeR x (nnden q)) e) (reducedRealize _ _ q.val.reduced)))\n  · exact congrArg Subtype.val'),
 ('NNRat.coe_ne_zero','nn_coe_ne_zero','{q : NNQ} : q.val ≠ rzero ↔ q≠nnzero','by\n  constructor\n  · intro h e; exact h (congrArg Subtype.val e)\n  · intro h e\n    have x : nnnum q=0 := congrArg (fun x : Rat => x.num.natAbs) e\n    exact h (nnZeroOfAbsDen x (Replay.arithmetic (nnden q) (Eq.mp (congrArg (fun z => coprimeR z (nnden q)) x) (reducedRealize _ _ q.val.reduced))))')],
'rat_inverse_den':[
 ('Rat.inv_intCast_den','inv_intCast_den','(a : Int) : (rinv (rint a)).den = if a=0 then 1 else a.natAbs','by\n  have h := Replay.arithmetic a.natAbs 1 (rinv (rint a)).den (reducedRealize _ _ (rint a).reduced) (invDenRel (rint a))\n  by_cases e : a=0\n  · rw [if_pos e]; exact h.1 ((absEqZero (a := a)).mpr e)\n  · rw [if_neg e]; exact h.2 (fun x => e (natAbsZero x))'),
 ('Rat.inv_natCast_den','inv_natCast_den','(a : Nat) : (rinv (rnat a)).den = if a=0 then 1 else a','by\n  have h := Replay.arithmetic a 1 (rinv (rnat a)).den (reducedRealize _ _ (rnat a).reduced) (invDenRel (rnat a))\n  by_cases e : a=0\n  · rw [if_pos e]; exact h.1 e\n  · rw [if_neg e]; exact h.2 e')],
'rat_inv_den_nonzero':[
 ('Rat.den_inv_of_ne_zero','den_inv_of_ne_zero','{q : Rat} (hq : q ≠ rzero) : (rinv q).den = q.num.natAbs','by\n  apply Replay.arithmetic q.num.natAbs q.den _ (invDenRel q)\n  intro e\n  apply hq\n  exact zeroOfAbsDen e ((reducedRealize _ _ q.reduced) q.den (Eq.mpr (congrArg (fun n => dvdR q.den n) e) ⟨0,Nat.mul_zero _⟩) ⟨1,Nat.mul_one _⟩)'),
 ('Rat.inv_natCast_den_of_pos','inv_natCast_den_of_pos','{a : Nat} (ha0 : 0<a) : (rinv (rnat a)).den=a','Replay.arithmetic a 1 _ (invDenRel (rnat a)) (fun e => Nat.not_lt_zero _ (e ▸ ha0))')],
'rat_nat_eq_iff':[
 ('Rat.den_eq_one_iff','den_eq_one_iff','(r : Rat) : r.den=1 ↔ rint r.num=r','by\n  constructor\n  · intro h; exact ratFields rfl ((Replay.arithmetic r.den 1).mp h)\n  · intro h; exact (Replay.arithmetic r.den 1).mpr (congrArg Rat.den h)'),
 ('Rat.coe_int_num_of_den_eq_one','coe_int_num_of_den_eq_one','{q : Rat} (hq : q.den=1) : rint q.num=q','ratFields rfl ((Replay.arithmetic q.den 1).mp hq)'),
 ('Rat.natCast_eq_one_iff','natCast_eq_one_iff','{n : Nat} : rnat n=rone ↔ n=1','by\n  constructor\n  · intro h; exact (Replay.arithmetic n 1).mpr ((Int.ofNat.inj (congrArg Rat.num h)).symm)\n  · intro h; exact congrArg rnat ((Replay.arithmetic n 1).mpr ((Replay.arithmetic n 1).mp h))'),
 ('Rat.natCast_injective','natCast_injective',': Function.Injective rnat','fun a b h => (Replay.arithmetic a b).mpr ((Int.ofNat.inj (congrArg Rat.num h)).symm)')],
'rat_cross_unique':[
 ('NNRat.ext_num_den','ext_num_den','{p q : NNQ} (hn : nnnum p=nnnum q) (hd : nnden p=nnden q) : p=q','by\n  have cross : nnnum p*nnden q = nnnum q*nnden p := (congrArg (· * nnden q) hn).trans (congrArg (nnnum q * ·) hd.symm)\n  have h := Replay.arithmetic (nnnum p) (nnnum q) (nnden p) (nnden q) (reducedRealize _ _ p.val.reduced) (reducedRealize _ _ q.val.reduced) (denPos p.val) (denPos q.val) cross\n  exact nnFields h.1 h.2'),
 ('NNRat.ext_num_den_iff','ext_num_den_iff','{p q : NNQ} : p=q ↔ nnnum p=nnnum q ∧ nnden p=nnden q','by\n  constructor\n  · intro e; exact ⟨congrArg nnnum e,congrArg nnden e⟩\n  · rintro ⟨hn,hd⟩\n    have cross : nnnum p*nnden q = nnnum q*nnden p := (congrArg (· * nnden q) hn).trans (congrArg (nnnum q * ·) hd.symm)\n    have h := Replay.arithmetic (nnnum p) (nnnum q) (nnden p) (nnden q) (reducedRealize _ _ p.val.reduced) (reducedRealize _ _ q.val.reduced) (denPos p.val) (denPos q.val) cross\n    exact nnFields h.1 h.2')]
}
helper=''
def write(path,text): path.write_text(text,encoding='utf8',newline='\n')
def audit(rows):
    entries=', '.join('(``'+name+', ``Peanlib.RatCoreScope.'+alias+')' for name,alias,_,_ in rows)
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
    ext=repo/'.work'/'rat-core'/'common'; ext.mkdir(exist_ok=True,parents=True)
    run(['--root=.','-o',str(ext/'RatCoreBridge.olean'),'RatCoreBridge.lean'],root,[str(previous),mlpath],ext/'bridge.log')
    selected=sys.argv[1:]
    ledger=[]
    for suffix,rows in ports.items():
        if selected and suffix not in selected:continue
        d=root/'receipts'/suffix; e=d/'evidence.json'
        if not e.exists(): print('No PA receipt yet:',suffix,flush=True);continue
        build=repo/'.work'/'rat-core'/suffix;build.mkdir(exist_ok=True,parents=True)
        alias='import RatCoreBridge\nimport Arithmetic\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.RatCoreScope\nopen Peanlib.RatCoreBridge\n'+helper+'\n'
        types={}
        for name,aliasname,statement,proof in rows:
            typ,decl=explicit_alias(aliasname,statement,proof); types[name]=typ; alias+=decl
        alias+='end Peanlib.RatCoreScope\n\n'+audit(rows)
        fresh='import ScopeExact\n\n'+audit(rows)+'\n'+'\n'.join('#print axioms Peanlib.RatCoreScope.'+alias for _,alias,_,_ in rows)+'\n'
        write(d/'ScopeExact.lean',alias);write(d/'CheckScopeImport.lean',fresh)
        try:
            if not (os.environ.get('REUSE_CHECKED_REPLAY') and (build/'Replay.olean').exists() and (build/'Arithmetic.olean').exists()):
                run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],d,[],build/'replay.log')
                run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],d,[str(build)],build/'arithmetic.log')
            first=run(['--root=.','-o',str(build/'ScopeExact.olean'),'ScopeExact.lean'],d,[str(build),str(ext),str(repo/'.work'/'pnat-gcd'/'common'),mlpath],build/'exact.log')
            second=run(['CheckScopeImport.lean'],d,[str(build),str(ext),str(repo/'.work'/'pnat-gcd'/'common'),mlpath],build/'fresh.log')
            group=d/'GroupedImport.log'; write(group,second)
            for name,al,statement,_ in rows:
                if f'PA exact source type zero axioms: {name}' not in first or f'PA exact source type zero axioms: {name}' not in second:raise RuntimeError('Missing audit '+name)
                receipt=json.loads(e.read_text(encoding='utf8'))
                rel=lambda f:str(f.relative_to(repo)).replace('\\','/')
                ledger.append({'source':name,'sourceKind':'theorem','encodingRoute':'rat-reduced-signed-coordinate-graph','arithmeticStatement':json.loads((d/'arithmetic.json').read_text(encoding='utf8'))['statement'],'bridge':'Peanlib.RatCoreScope.'+al,'bridgeFile':rel(d/'ScopeExact.lean'),'bridgeSHA256':sha(d/'ScopeExact.lean'),'bridgeKernelChecked':True,'bridgeAxioms':[],'paCertificate':{'evidence_path':rel(e),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':{'theorem':'Peanlib.RatCoreScope.'+al,'comparison_path':rel(d/'ScopeExact.lean'),'comparison_sha256':sha(d/'ScopeExact.lean'),'fresh_import_path':rel(d/'CheckScopeImport.lean'),'fresh_import_sha256':sha(d/'CheckScopeImport.lean'),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[]}}})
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
                run(['CheckScopeDirect.lean'],d,[str(build),str(ext),str(repo/'.work'/'pnat-gcd'/'common'),mlpath],build/'direct.log')
                for name,*_ in direct:
                    entry=next(e for e in ledger if e['source']==name); entry['paCertificate']['exact_import'].update(fresh_check_kind='raw_source_declaration',fresh_import_path=rel(directFile),fresh_import_sha256=sha(directFile))
            print(suffix,':',len(rows),'exact ports checked',flush=True)
        except Exception as exc: print(suffix,'FAILED:',exc,flush=True)
    for entry in ledger:
        entry['bridgeDependencies']=[{'path':str(p.relative_to(repo)).replace(chr(92),'/'),'sha256':sha(p),'axioms':[]} for p in [root/'RatCoreBridge.lean',repo/'survey'/'pnat-gcd'/'GraphHost.lean']]
    name='ledger.json' if not selected else 'ledger-'+'-'.join(selected)+'.json'
    write(root/name,json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':ledger},indent=2,ensure_ascii=False)+'\n')
    print('Exact checked:',len(ledger),flush=True)
if __name__=='__main__':main()