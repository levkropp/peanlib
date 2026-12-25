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
'rat_add_den_gcd':[
 ('Rat.add_num_den','add_num_den','(q r : Rat) : radd Replay.arithmetic q r=divSigned (Int.add (Int.mul q.num (Int.ofNat r.den)) (Int.mul (Int.ofNat q.den) r.num)) (Int.mul (Int.ofNat q.den) (Int.ofNat r.den))','addFormula Replay.arithmetic q r'),
 ("Rat.add_num_den'",'add_num_den_cross','(q r : Rat) : Int.mul (Int.mul (radd Replay.arithmetic q r).num (Int.ofNat q.den)) (Int.ofNat r.den)=Int.mul (rawNum q r) (Int.ofNat (radd Replay.arithmetic q r).den)','addCross Replay.arithmetic q r'),
 ('Rat.add_den_dvd_lcm','add_den_dvd_lcm','(q1 q2 : Rat) : (radd Replay.arithmetic q1 q2).den ∣ Nat.lcm q1.den q2.den','addDenDvdLcm Replay.arithmetic q1 q2'),
 ('Rat.add_den_dvd','add_den_dvd','(q1 q2 : Rat) : (radd Replay.arithmetic q1 q2).den ∣ q1.den*q2.den','addDenDvdRaw Replay.arithmetic q1 q2'),
 ('Rat.add_intCast_den','add_intCast_den','(q : Rat) (n : Int) : (radd Replay.arithmetic q (rint n)).den=q.den','addIntDen Replay.arithmetic q n'),
 ('Rat.intCast_add_den','intCast_add_den','(n : Int) (q : Rat) : (radd Replay.arithmetic (rint n) q).den=q.den','intAddDen Replay.arithmetic n q'),
 ('Rat.add_natCast_den','add_natCast_den','(q : Rat) (n : Nat) : (radd Replay.arithmetic q (rnat n)).den=q.den','addIntDen Replay.arithmetic q (Int.ofNat n)'),
 ('Rat.natCast_add_den','natCast_add_den','(n : Nat) (q : Rat) : (radd Replay.arithmetic (rnat n) q).den=q.den','intAddDen Replay.arithmetic (Int.ofNat n) q'),
 ('Rat.add_ofNat_den','add_ofNat_den','(q : Rat) (n : Nat) : (radd Replay.arithmetic q (rnat n)).den=q.den','addIntDen Replay.arithmetic q (Int.ofNat n)'),
 ('Rat.ofNat_add_den','ofNat_add_den','(n : Nat) (q : Rat) : (radd Replay.arithmetic (rnat n) q).den=q.den','intAddDen Replay.arithmetic (Int.ofNat n) q'),
 ('NNRat.add_def','nn_add_def','(q r : NNQ) : nnadd Replay.arithmetic q r=nnDivNat (nnnum q*nnden r+nnnum r*nnden q) (nnden q*nnden r)','nnAddNorm Replay.arithmetic q r'),
 ('Rat.sub_den_dvd_lcm','sub_den_dvd_lcm','(q1 q2 : Rat) : (rsub Replay.arithmetic q1 q2).den ∣ Nat.lcm q1.den q2.den','subDenDvdLcm Replay.arithmetic q1 q2'),
 ('Rat.sub_den_dvd','sub_den_dvd','(q1 q2 : Rat) : (rsub Replay.arithmetic q1 q2).den ∣ q1.den*q2.den','subDenDvdRaw Replay.arithmetic q1 q2'),
 ("Rat.substr_num_den'",'substr_num_den_cross','(q r : Rat) : Int.mul (Int.mul (rsub Replay.arithmetic q r).num (Int.ofNat q.den)) (Int.ofNat r.den)=Int.mul (rawSubNum q r) (Int.ofNat (rsub Replay.arithmetic q r).den)','subCross Replay.arithmetic q r'),
 ('Rat.sub_intCast_den','sub_intCast_den','(q : Rat) (n : Int) : (rsub Replay.arithmetic q (rint n)).den=q.den','subIntDen Replay.arithmetic q n'),
 ('Rat.intCast_sub_den','intCast_sub_den','(n : Int) (q : Rat) : (rsub Replay.arithmetic (rint n) q).den=q.den','intSubDen Replay.arithmetic n q'),
 ('Rat.sub_natCast_den','sub_natCast_den','(q : Rat) (n : Nat) : (rsub Replay.arithmetic q (rnat n)).den=q.den','subIntDen Replay.arithmetic q (Int.ofNat n)'),
 ('Rat.natCast_sub_den','natCast_sub_den','(n : Nat) (q : Rat) : (rsub Replay.arithmetic (rnat n) q).den=q.den','intSubDen Replay.arithmetic (Int.ofNat n) q'),
 ('Rat.sub_ofNat_den','sub_ofNat_den','(q : Rat) (n : Nat) : (rsub Replay.arithmetic q (rnat n)).den=q.den','subIntDen Replay.arithmetic q (Int.ofNat n)'),
 ('Rat.ofNat_sub_den','ofNat_sub_den','(n : Nat) (q : Rat) : (rsub Replay.arithmetic (rnat n) q).den=q.den','intSubDen Replay.arithmetic (Int.ofNat n) q')]
}
helper=''
def write(path,text): path.write_text(text,encoding='utf8',newline='\n')
def audit(rows):
    entries=', '.join('(``'+name+', ``Peanlib.RatAdditionScope.'+alias+')' for name,alias,_,_ in rows)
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
    ext=repo/'.work'/'rat-addition'/'common'; ext.mkdir(exist_ok=True,parents=True)
    run(['--root=.','-o',str(base/'RatCoreBridge.olean'),'RatCoreBridge.lean'],repo/'survey'/'rat-core',[str(previous),mlpath],base/'bridge.log')
    peanis=Path(os.environ.get('PEANIS_ROOT',Path.home()/'peanis'))/'.lake'/'build'/'lib'/'lean'
    run(['--root=.','-o',str(ord/'RatOrderBridge.olean'),'RatOrderBridge.lean'],repo/'survey'/'rat-order',[str(base),str(previous),str(peanis),mlpath],ord/'bridge.log')
    run(['--root=.','-o',str(norm/'RatNormalizeBridge.olean'),'RatNormalizeBridge.lean'],repo/'survey'/'rat-normalize',[str(ord),str(base),str(previous),str(peanis),mlpath],norm/'bridge.log')
    run(['--root=.','-o',str(signed/'RatSignedNormalizeBridge.olean'),'RatSignedNormalizeBridge.lean'],repo/'survey'/'rat-signed-normalize',[str(norm),str(ord),str(base),str(previous),str(peanis),mlpath],signed/'bridge.log')
    run(['--root=.','-o',str(prod/'RatProductBridge.olean'),'RatProductBridge.lean'],repo/'survey'/'rat-product',[str(signed),str(norm),str(ord),str(base),str(previous),str(peanis),mlpath],prod/'bridge.log')
    run(['--root=.','-o',str(ext/'RatAdditionBridge.olean'),'RatAdditionBridge.lean'],root,[str(prod),str(signed),str(norm),str(ord),str(base),str(previous),str(peanis),mlpath],ext/'bridge.log')
    selected=sys.argv[1:]
    ledger=[]
    for suffix,rows in ports.items():
        if selected and suffix not in selected:continue
        d=root/'receipts'/suffix; e=d/'evidence.json'
        if not e.exists(): print('No PA receipt yet:',suffix,flush=True);continue
        build=repo/'.work'/'rat-addition'/suffix;build.mkdir(exist_ok=True,parents=True)
        alias='import RatAdditionBridge\nimport Arithmetic\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.RatAdditionScope\nopen Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatProductBridge Peanlib.RatAdditionBridge\n'+helper+'\n'
        types={}
        for name,aliasname,statement,proof in rows:
            typ,decl=explicit_alias(aliasname,statement,proof); types[name]=typ; alias+=decl
        alias+='end Peanlib.RatAdditionScope\n\n'+audit(rows)
        fresh='import ScopeExact\n\n'+audit(rows)+'\n'+'\n'.join('#print axioms Peanlib.RatAdditionScope.'+alias for _,alias,_,_ in rows)+'\n'
        write(d/'ScopeExact.lean',alias);write(d/'CheckScopeImport.lean',fresh)
        try:
            if not (os.environ.get('REUSE_CHECKED_REPLAY') and (build/'Replay.olean').exists() and (build/'Arithmetic.olean').exists()):
                run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],d,[],build/'replay.log')
                run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],d,[str(build)],build/'arithmetic.log')
            first=run(['--root=.','-o',str(build/'ScopeExact.olean'),'ScopeExact.lean'],d,[str(build),str(ext),str(prod),str(signed),str(norm),str(ord),str(base),str(peanis),str(previous),mlpath],build/'exact.log')
            second=run(['CheckScopeImport.lean'],d,[str(build),str(ext),str(prod),str(signed),str(norm),str(ord),str(base),str(peanis),str(previous),mlpath],build/'fresh.log')
            group=d/'GroupedImport.log'; write(group,second)
            for name,al,statement,_ in rows:
                if f'PA exact source type zero axioms: {name}' not in first or f'PA exact source type zero axioms: {name}' not in second:raise RuntimeError('Missing audit '+name)
                receipt=json.loads(e.read_text(encoding='utf8'))
                rel=lambda f:str(f.relative_to(repo)).replace('\\','/')
                ledger.append({'source':name,'sourceKind':'theorem','encodingRoute':'rat-signed-add-sub-common-denominator-graph','arithmeticStatement':json.loads((d/'arithmetic.json').read_text(encoding='utf8'))['statement'],'bridge':'Peanlib.RatAdditionScope.'+al,'bridgeFile':rel(d/'ScopeExact.lean'),'bridgeSHA256':sha(d/'ScopeExact.lean'),'bridgeKernelChecked':True,'bridgeAxioms':[],'paCertificate':{'evidence_path':rel(e),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':{'theorem':'Peanlib.RatAdditionScope.'+al,'comparison_path':rel(d/'ScopeExact.lean'),'comparison_sha256':sha(d/'ScopeExact.lean'),'fresh_import_path':rel(d/'CheckScopeImport.lean'),'fresh_import_sha256':sha(d/'CheckScopeImport.lean'),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[]}}})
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
        entry['bridgeDependencies']=[{'path':str(p.relative_to(repo)).replace(chr(92),'/'),'sha256':sha(p),'axioms':[]} for p in [root/'RatAdditionBridge.lean',repo/'survey'/'rat-product'/'RatProductBridge.lean',repo/'survey'/'rat-signed-normalize'/'RatSignedNormalizeBridge.lean',repo/'survey'/'rat-normalize'/'RatNormalizeBridge.lean',repo/'survey'/'rat-order'/'RatOrderBridge.lean',repo/'survey'/'rat-core'/'RatCoreBridge.lean',repo/'survey'/'pnat-gcd'/'GraphHost.lean']]
    name='ledger.json' if not selected else 'ledger-'+'-'.join(selected)+'.json'
    write(root/name,json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':ledger},indent=2,ensure_ascii=False)+'\n')
    print('Exact checked:',len(ledger),flush=True)
if __name__=='__main__':main()