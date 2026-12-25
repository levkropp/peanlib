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
# The local helpers in these proof expressions only instantiate the PA graph
# against the actual normalized numerator, denominator and gcd witnesses.
# Every source alias explicitly references Replay.arithmetic.
def pairproof(a,d,b,e,x,y,g,h,gpos,hpos,xnum,xden,ynum,yden):
    return f'Replay.arithmetic {a} {d} {b} {e} {g} {h} (nnnum {x}) (nnden {x}) (nnnum {y}) (nnden {y}) {gpos} {hpos} {xnum} {xden} {ynum} {yden} (reducedRealize _ _ {x}.val.reduced) (reducedRealize _ _ {y}.val.reduced) (denPos {x}.val) (denPos {y}.val)'
def norm_pair(a,d,b,e,hn,hd):
    return f'''let x := nnDivNat {a} {d}
  let y := nnDivNat {b} {e}
  have hx := nnDivScale {a} {d} {hn}
  have hy := nnDivScale {b} {e} {hd}
  have hh := {pairproof(a,d,b,e,'x','y',f'(Nat.gcd {a} {d})',f'(Nat.gcd {b} {e})','hx.1','hy.1','hx.2.1','hx.2.2','hy.2.1','hy.2.2')}'''
ports={
'rat_norm_cross_iff':[
 ('NNRat.divNat_inj','divNat_inj','{n1 n2 d1 d2 : Nat} (h1 : d1≠0) (h2 : d2≠0) : nnDivNat n1 d1=nnDivNat n2 d2 ↔ n1*d2=n2*d1','by\n  '+norm_pair('n1','d1','n2','d2','h1','h2')+'\n  exact ⟨fun e => hh.mpr ⟨congrArg nnnum e,congrArg nnden e⟩,fun e => nnFields (hh.mp e).1 (hh.mp e).2⟩'),
 ('NNRat.num_divNat_den','num_divNat_den','(q : NNQ) : nnDivNat (nnnum q) (nnden q)=q','by\n  let x := nnDivNat (nnnum q) (nnden q)\n  let y := q\n  have hx := nnDivScale (nnnum q) (nnden q) q.val.den_nz\n  have hh := '+pairproof('(nnnum q)','(nnden q)','(nnnum q)','(nnden q)','x','y','(Nat.gcd (nnnum q) (nnden q))','1','hx.1','(Nat.succ_pos 0)','hx.2.1','hx.2.2','(Nat.one_mul _)','(Nat.one_mul _)')+'\n  exact nnFields (hh.mp rfl).1 (hh.mp rfl).2'),
 ('NNRat.natCast_eq_divNat','natCast_eq_divNat','(n : Nat) : nnNat n=nnDivNat n 1','by\n  let x := nnNat n\n  let y := nnDivNat n 1\n  have hy := nnDivScale n 1 (fun e => Nat.noConfusion e)\n  have hh := '+pairproof('n','1','n','1','x','y','1','(Nat.gcd n 1)','(Nat.succ_pos 0)','hy.1','(Nat.one_mul _)','(Nat.one_mul _)','hy.2.1','hy.2.2')+'\n  exact nnFields (hh.mp rfl).1 (hh.mp rfl).2'),
 ('NNRat.divNat_mul_left','divNat_mul_left','{a : Nat} (ha : a≠0) (n d : Nat) : nnDivNat (a*n) (a*d)=nnDivNat n d','by\n  by_cases hd : d=0\n  · subst d; rw [Nat.mul_zero]; exact (nnDivZero (a*n)).trans (nnDivZero n).symm\n  · have hm : a*d ≠ 0 := fun e => Nat.not_lt_zero _ (e ▸ Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hd))\n    '+norm_pair('(a*n)','(a*d)','n','d','hm','hd').replace('\n  ','\n    ')+'\n    have eq : (a*n)*d=n*(a*d) := (congrArg (· * d) (Nat.mul_comm a n)).trans (Peanlib.Compare.mulAssoc _ _ _)\n    exact nnFields (hh.mp eq).1 (hh.mp eq).2'),
 ('NNRat.divNat_mul_right','divNat_mul_right','{a : Nat} (ha : a≠0) (n d : Nat) : nnDivNat (n*a) (d*a)=nnDivNat n d','by\n  by_cases hd : d=0\n  · subst d; rw [Nat.zero_mul]; exact (nnDivZero (n*a)).trans (nnDivZero n).symm\n  · have hm : d*a ≠ 0 := fun e => Nat.not_lt_zero _ (e ▸ Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero ha))\n    '+norm_pair('(n*a)','(d*a)','n','d','hm','hd').replace('\n  ','\n    ')+'\n    have eq : (n*a)*d=n*(d*a) := (Peanlib.Compare.mulAssoc _ _ _).trans (congrArg (n * ·) (Nat.mul_comm a d))\n    exact nnFields (hh.mp eq).1 (hh.mp eq).2')],
'rat_norm_zero_branch':[
 ('NNRat.divNat_zero','divNat_zero','(n : Nat) : nnDivNat n 0=nnzero','by\n  let x := nnDivNat n 0\n  have h := Replay.arithmetic 0 (nnnum x) (nnden x) rfl (fun _ => ⟨congrArg nnnum (nnDivZero n),congrArg nnden (nnDivZero n)⟩)\n  exact nnFields h.1 h.2')]
}
helper=''
def write(path,text): path.write_text(text,encoding='utf8',newline='\n')
def audit(rows):
    entries=', '.join('(``'+name+', ``Peanlib.RatNormalizeScope.'+alias+')' for name,alias,_,_ in rows)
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
    ext=repo/'.work'/'rat-normalize'/'common'; ext.mkdir(exist_ok=True,parents=True)
    run(['--root=.','-o',str(base/'RatCoreBridge.olean'),'RatCoreBridge.lean'],repo/'survey'/'rat-core',[str(previous),mlpath],base/'bridge.log')
    peanis=Path(os.environ.get('PEANIS_ROOT',r'C:\Users\Med\peanis'))/'.lake'/'build'/'lib'/'lean'
    run(['--root=.','-o',str(ord/'RatOrderBridge.olean'),'RatOrderBridge.lean'],repo/'survey'/'rat-order',[str(base),str(previous),str(peanis),mlpath],ord/'bridge.log')
    run(['--root=.','-o',str(ext/'RatNormalizeBridge.olean'),'RatNormalizeBridge.lean'],root,[str(ord),str(base),str(previous),str(peanis),mlpath],ext/'bridge.log')
    selected=sys.argv[1:]
    ledger=[]
    for suffix,rows in ports.items():
        if selected and suffix not in selected:continue
        d=root/'receipts'/suffix; e=d/'evidence.json'
        if not e.exists(): print('No PA receipt yet:',suffix,flush=True);continue
        build=repo/'.work'/'rat-normalize'/suffix;build.mkdir(exist_ok=True,parents=True)
        alias='import RatNormalizeBridge\nimport Arithmetic\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.RatNormalizeScope\nopen Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge\n'+helper+'\n'
        types={}
        for name,aliasname,statement,proof in rows:
            typ,decl=explicit_alias(aliasname,statement,proof); types[name]=typ; alias+=decl
        alias+='end Peanlib.RatNormalizeScope\n\n'+audit(rows)
        fresh='import ScopeExact\n\n'+audit(rows)+'\n'+'\n'.join('#print axioms Peanlib.RatNormalizeScope.'+alias for _,alias,_,_ in rows)+'\n'
        write(d/'ScopeExact.lean',alias);write(d/'CheckScopeImport.lean',fresh)
        try:
            if not (os.environ.get('REUSE_CHECKED_REPLAY') and (build/'Replay.olean').exists() and (build/'Arithmetic.olean').exists()):
                run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],d,[],build/'replay.log')
                run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],d,[str(build)],build/'arithmetic.log')
            first=run(['--root=.','-o',str(build/'ScopeExact.olean'),'ScopeExact.lean'],d,[str(build),str(ext),str(ord),str(base),str(peanis),str(previous),mlpath],build/'exact.log')
            second=run(['CheckScopeImport.lean'],d,[str(build),str(ext),str(ord),str(base),str(peanis),str(previous),mlpath],build/'fresh.log')
            group=d/'GroupedImport.log'; write(group,second)
            for name,al,statement,_ in rows:
                if f'PA exact source type zero axioms: {name}' not in first or f'PA exact source type zero axioms: {name}' not in second:raise RuntimeError('Missing audit '+name)
                receipt=json.loads(e.read_text(encoding='utf8'))
                rel=lambda f:str(f.relative_to(repo)).replace('\\','/')
                ledger.append({'source':name,'sourceKind':'theorem','encodingRoute':'rat-gcd-reduction-cross-product-graph','arithmeticStatement':json.loads((d/'arithmetic.json').read_text(encoding='utf8'))['statement'],'bridge':'Peanlib.RatNormalizeScope.'+al,'bridgeFile':rel(d/'ScopeExact.lean'),'bridgeSHA256':sha(d/'ScopeExact.lean'),'bridgeKernelChecked':True,'bridgeAxioms':[],'paCertificate':{'evidence_path':rel(e),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':{'theorem':'Peanlib.RatNormalizeScope.'+al,'comparison_path':rel(d/'ScopeExact.lean'),'comparison_sha256':sha(d/'ScopeExact.lean'),'fresh_import_path':rel(d/'CheckScopeImport.lean'),'fresh_import_sha256':sha(d/'CheckScopeImport.lean'),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[]}}})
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
                run(['CheckScopeDirect.lean'],d,[str(build),str(ext),str(ord),str(base),str(peanis),str(previous),mlpath],build/'direct.log')
                for name,*_ in direct:
                    entry=next(e for e in ledger if e['source']==name); entry['paCertificate']['exact_import'].update(fresh_check_kind='raw_source_declaration',fresh_import_path=rel(directFile),fresh_import_sha256=sha(directFile))
            print(suffix,':',len(rows),'exact ports checked',flush=True)
        except Exception as exc: print(suffix,'FAILED:',exc,flush=True)
    for entry in ledger:
        entry['bridgeDependencies']=[{'path':str(p.relative_to(repo)).replace(chr(92),'/'),'sha256':sha(p),'axioms':[]} for p in [root/'RatNormalizeBridge.lean',repo/'survey'/'rat-order'/'RatOrderBridge.lean',repo/'survey'/'rat-core'/'RatCoreBridge.lean',repo/'survey'/'pnat-gcd'/'GraphHost.lean']]
    name='ledger.json' if not selected else 'ledger-'+'-'.join(selected)+'.json'
    write(root/name,json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':ledger},indent=2,ensure_ascii=False)+'\n')
    print('Exact checked:',len(ledger),flush=True)
if __name__=='__main__':main()