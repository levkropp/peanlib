"""Exact Rat and NNRat Mathlib source types from standalone PA arithmetic imports."""
from pathlib import Path
import json, os, subprocess, sys, hashlib
root=Path(__file__).resolve().parent
repo=root.parent.parent
workspace=Path(os.environ.get('MATHLIB_WORKSPACE',Path.home()/'landau-windows'/'lean'))
mathlib=Path(os.environ.get('MATHLIB_ROOT',workspace/'.lake/packages/mathlib'))
assert subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()=='0df444a360eaa60ab8c11dca51a86af692955474'
assert subprocess.check_output(['git','-C',str(mathlib),'status','--porcelain','--untracked-files=no'],text=True).strip()==''
mlpath=subprocess.check_output(['lake','env','node','-p','process.env.LEAN_PATH'],cwd=workspace,text=True).strip().splitlines()[-1]
mlpath=os.pathsep.join(str((workspace/Path(p)).resolve()) for p in mlpath.split(os.pathsep) if p)
ports={
'rat_product_cross_reduce':[
 ("Rat.div_def'",'div_def','(q r : Rat) : rdiv Replay.arithmetic q r=divSigned (Int.mul q.num (Int.ofNat r.den)) (Int.mul (Int.ofNat q.den) r.num)','rdivFormula Replay.arithmetic q r'),
 ('Rat.intCast_div_eq_divInt','intCast_div_eq_divInt','(n d : Int) : rdiv Replay.arithmetic (rint n) (rint d)=divSigned n d','rdivInt Replay.arithmetic n d'),
 ('Rat.natCast_div_eq_divInt','natCast_div_eq_divInt','(n d : Nat) : rdiv Replay.arithmetic (rnat n) (rnat d)=divSigned (Int.ofNat n) (Int.ofNat d)','rdivInt Replay.arithmetic (Int.ofNat n) (Int.ofNat d)'),
 ('Rat.num_div_eq_of_coprime','num_div_eq_of_coprime','{a b : Int} (hb0 : 0<b) (h : Nat.Coprime a.natAbs b.natAbs) : (rdiv Replay.arithmetic (rint a) (rint b)).num=a','(divReduced Replay.arithmetic a b hb0 h).1'),
 ('Rat.den_div_eq_of_coprime','den_div_eq_of_coprime','{a b : Int} (hb0 : 0<b) (h : Nat.Coprime a.natAbs b.natAbs) : Int.ofNat (rdiv Replay.arithmetic (rint a) (rint b)).den=b','(divReduced Replay.arithmetic a b hb0 h).2'),
 ('Rat.div_int_inj','div_int_inj','{a b c d : Int} (hb0 : 0<b) (hd0 : 0<d) (h1 : Nat.Coprime a.natAbs b.natAbs) (h2 : Nat.Coprime c.natAbs d.natAbs) (h : rdiv Replay.arithmetic (rint a) (rint b)=rdiv Replay.arithmetic (rint c) (rint d)) : a=c ∧ b=d','by\n  have e := divReduced Replay.arithmetic a b hb0 h1\n  have f := divReduced Replay.arithmetic c d hd0 h2\n  exact ⟨e.1.symm.trans ((congrArg Rat.num h).trans f.1),e.2.symm.trans ((congrArg (fun z : Rat => Int.ofNat z.den) h).trans f.2)⟩'),
 ('Rat.exists_eq_mul_div_num_and_eq_mul_div_den','exists_eq_mul_div_num_and_eq_mul_div_den','(n : Int) {d : Int} (d_ne_zero : d≠0) : ∃ c : Int, n=Int.mul c (rdiv Replay.arithmetic (rint n) (rint d)).num ∧ d=Int.mul c (Int.ofNat (rdiv Replay.arithmetic (rint n) (rint d)).den)','by\n  rw [rdivInt Replay.arithmetic]\n  exact divScale n d d_ne_zero'),
 ('Rat.den_div_intCast_eq_one_iff','den_div_intCast_eq_one_iff','(m n : Int) (hn : n≠0) : (rdiv Replay.arithmetic (rint m) (rint n)).den=1 ↔ idvd n m','by\n  rw [rdivInt Replay.arithmetic]\n  exact divDenOneIff m n hn'),
 ('Rat.den_div_natCast_eq_one_iff','den_div_natCast_eq_one_iff','(m n : Nat) (hn : n≠0) : (rdiv Replay.arithmetic (rnat m) (rnat n)).den=1 ↔ n∣m','by\n  have h : (Int.ofNat n)≠0 := fun e => hn (Int.ofNat.inj e)\n  have e := rdivInt Replay.arithmetic (Int.ofNat m) (Int.ofNat n)\n  exact ⟨fun z => (Peanlib.Compare.dvdIff n m).mp (intDvdToAbs ((divDenOneIff (Int.ofNat m) (Int.ofNat n) h).mp ((congrArg Rat.den e).symm.trans z))),fun z => (congrArg Rat.den e).trans ((divDenOneIff (Int.ofNat m) (Int.ofNat n) h).mpr (absDvdToInt ((Peanlib.Compare.dvdIff n m).mpr z)))⟩')]
}
helper=''
def write(path,text): path.write_text(text,encoding='utf8',newline='\n')
def audit(rows):
    entries=', '.join('(``'+name+', ``Peanlib.RatDivisionScope.'+alias+')' for name,alias,_,_ in rows)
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
    ord=repo/'.work'/'rat-order'/'common'; ord.mkdir(exist_ok=True,parents=True)
    norm=repo/'.work'/'rat-normalize'/'common'; norm.mkdir(exist_ok=True,parents=True)
    signed=repo/'.work'/'rat-signed-normalize'/'common'; signed.mkdir(exist_ok=True,parents=True)
    prod=repo/'.work'/'rat-product'/'common'; prod.mkdir(exist_ok=True,parents=True)
    ext=repo/'.work'/'rat-division'/'common'; ext.mkdir(exist_ok=True,parents=True)
    run(['--root=.','-o',str(base/'RatCoreBridge.olean'),'RatCoreBridge.lean'],repo/'survey'/'rat-core',[str(previous),mlpath],base/'bridge.log')
    peanis=Path(os.environ.get('PEANIS_ROOT',Path.home()/'peanis'))/'.lake'/'build'/'lib'/'lean'
    run(['--root=.','-o',str(ord/'RatOrderBridge.olean'),'RatOrderBridge.lean'],repo/'survey'/'rat-order',[str(base),str(previous),str(peanis),mlpath],ord/'bridge.log')
    run(['--root=.','-o',str(norm/'RatNormalizeBridge.olean'),'RatNormalizeBridge.lean'],repo/'survey'/'rat-normalize',[str(ord),str(base),str(previous),str(peanis),mlpath],norm/'bridge.log')
    run(['--root=.','-o',str(signed/'RatSignedNormalizeBridge.olean'),'RatSignedNormalizeBridge.lean'],repo/'survey'/'rat-signed-normalize',[str(norm),str(ord),str(base),str(previous),str(peanis),mlpath],signed/'bridge.log')
    run(['--root=.','-o',str(prod/'RatProductBridge.olean'),'RatProductBridge.lean'],repo/'survey'/'rat-product',[str(signed),str(norm),str(ord),str(base),str(previous),str(peanis),mlpath],prod/'bridge.log')
    run(['--root=.','-o',str(ext/'RatDivisionBridge.olean'),'RatDivisionBridge.lean'],root,[str(prod),str(signed),str(norm),str(ord),str(base),str(previous),str(peanis),mlpath],ext/'bridge.log')
    selected=sys.argv[1:]
    ledger=[]
    for suffix,rows in ports.items():
        if selected and suffix not in selected:continue
        d=root/'receipts'/suffix; d.mkdir(parents=True,exist_ok=True); receiptDir=repo/'survey'/'rat-product'/'receipts'/suffix; e=receiptDir/'evidence.json'
        if not e.exists(): print('No PA receipt yet:',suffix,flush=True);continue
        build=repo/'.work'/'rat-division'/suffix;build.mkdir(exist_ok=True,parents=True)
        alias='import RatDivisionBridge\nimport Arithmetic\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.RatDivisionScope\nopen Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge\n'+helper+'\n'
        types={}
        for name,aliasname,statement,proof in rows:
            typ,decl=explicit_alias(aliasname,statement,proof); types[name]=typ; alias+=decl
        alias+='end Peanlib.RatDivisionScope\n\n'+audit(rows)
        fresh='import ScopeExact\n\n'+audit(rows)+'\n'+'\n'.join('#print axioms Peanlib.RatDivisionScope.'+alias for _,alias,_,_ in rows)+'\n'
        write(d/'ScopeExact.lean',alias);write(d/'CheckScopeImport.lean',fresh)
        try:
            if not (os.environ.get('REUSE_CHECKED_REPLAY') and (build/'Replay.olean').exists() and (build/'Arithmetic.olean').exists()):
                run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],receiptDir,[],build/'replay.log')
                run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],receiptDir,[str(build)],build/'arithmetic.log')
            first=run(['--root=.','-o',str(build/'ScopeExact.olean'),'ScopeExact.lean'],d,[str(build),str(ext),str(prod),str(signed),str(norm),str(ord),str(base),str(peanis),str(previous),mlpath],build/'exact.log')
            second=run(['CheckScopeImport.lean'],d,[str(build),str(ext),str(prod),str(signed),str(norm),str(ord),str(base),str(peanis),str(previous),mlpath],build/'fresh.log')
            group=d/'GroupedImport.log'; write(group,second)
            for name,al,statement,_ in rows:
                if f'PA exact source type zero axioms: {name}' not in first or f'PA exact source type zero axioms: {name}' not in second:raise RuntimeError('Missing audit '+name)
                receipt=json.loads(e.read_text(encoding='utf8'))
                rel=lambda f:str(f.relative_to(repo)).replace('\\','/')
                ledger.append({'source':name,'sourceKind':'theorem','encodingRoute':'rat-field-division-cross-gcd-graph','arithmeticStatement':json.loads((receiptDir/'arithmetic.json').read_text(encoding='utf8'))['statement'],'bridge':'Peanlib.RatDivisionScope.'+al,'bridgeFile':rel(d/'ScopeExact.lean'),'bridgeSHA256':sha(d/'ScopeExact.lean'),'bridgeKernelChecked':True,'bridgeAxioms':[],'paCertificate':{'evidence_path':rel(e),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':{'theorem':'Peanlib.RatDivisionScope.'+al,'comparison_path':rel(d/'ScopeExact.lean'),'comparison_sha256':sha(d/'ScopeExact.lean'),'fresh_import_path':rel(d/'CheckScopeImport.lean'),'fresh_import_sha256':sha(d/'CheckScopeImport.lean'),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[]}}})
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
                run(['CheckScopeDirect.lean'],d,[str(build),str(ext),str(prod),str(signed),str(norm),str(ord),str(base),str(peanis),str(previous),mlpath],build/'direct.log')
                for name,*_ in direct:
                    entry=next(e for e in ledger if e['source']==name); entry['paCertificate']['exact_import'].update(fresh_check_kind='raw_source_declaration',fresh_import_path=rel(directFile),fresh_import_sha256=sha(directFile))
            print(suffix,':',len(rows),'exact ports checked',flush=True)
        except Exception as exc: print(suffix,'FAILED:',exc,flush=True)
    for entry in ledger:
        entry['bridgeDependencies']=[{'path':str(p.relative_to(repo)).replace(chr(92),'/'),'sha256':sha(p),'axioms':[]} for p in [root/'RatDivisionBridge.lean',repo/'survey'/'rat-product'/'RatProductBridge.lean',repo/'survey'/'rat-signed-normalize'/'RatSignedNormalizeBridge.lean',repo/'survey'/'rat-normalize'/'RatNormalizeBridge.lean',repo/'survey'/'rat-order'/'RatOrderBridge.lean',repo/'survey'/'rat-core'/'RatCoreBridge.lean',repo/'survey'/'pnat-gcd'/'GraphHost.lean']]
    name='ledger.json' if not selected else 'ledger-'+'-'.join(selected)+'.json'
    write(root/name,json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':ledger},indent=2,ensure_ascii=False)+'\n')
    print('Exact checked:',len(ledger),flush=True)
if __name__=='__main__':main()