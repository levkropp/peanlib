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
def scaled(sign, a='a',b='b',hb='hb'):
    reverse=sign in ('Pos','Nonneg')
    x='ineg' if reverse else 'ipos'; y='ipos' if reverse else 'ineg'
    xh='2.2' if reverse else '2.1'; yh='2.1' if reverse else '2.2'
    return f'''let q := normSigned {a} {b}
  have s := normSignedCoords {a} {b} {hb}
  have t := Replay.arithmetic ({x} {a}) ({y} {a}) (Nat.gcd {a}.natAbs {b}) ({x} q.num) ({y} q.num) s.1 s.{xh} s.{yh}
  exact (rat{sign}Sign q).trans (t.trans (int{sign}Sign {a}).symm)'''
def signedImp(sign,a,b,ha,hb):
    return f'({scaled(sign,a,b,hb).replace("exact (rat","exact (rat")})' # not used; explicit proof strings below
def posProof(sign):
    reverse=sign in ('Pos','Nonneg')
    x='ineg' if reverse else 'ipos'; y='ipos' if reverse else 'ineg'
    xh='2.2' if reverse else '2.1'; yh='2.1' if reverse else '2.2'
    return f'''let q := normSigned a b
  have s := normSignedCoords a b hb
  have t := Replay.arithmetic ({x} a) ({y} a) (Nat.gcd a.natAbs b) ({x} q.num) ({y} q.num) s.1 s.{xh} s.{yh}
  exact (rat{sign}Sign q).mpr (t.mpr ((int{sign}Sign a).mp ha))'''
def unguarded(sign):
    return 'by\n  by_cases hb : b=0\n  · rw [hb,normZeroDen]; rfl\n  · '+posProof(sign).replace('\n  ','\n    ')
def divzero_backward(a,b,ha,hb):
    return f'''have s := divAbsScale {a} {b} {hb}
  have h := Replay.arithmetic {a}.natAbs (Nat.gcd {a}.natAbs {b}.natAbs) (divSigned {a} {b}).num.natAbs (divSigned {a} {b}).den s.1 s.2.1 (reducedRealize _ _ (divSigned {a} {b}).reduced) ((absEqZero (a := {a})).mpr {ha})
  exact zeroOfAbsDen h.1 h.2'''
def coprime_one(z):
    return f"(Replay.arithmetic ({z}).natAbs 1 (Nat.gcd ({z}).natAbs 1) (gcdGraph _ _)).mp (reducedRealize _ _ (gcdOne ({z}).natAbs))"
ports={
'rat_signed_scale_lt':[
 ('Rat.mkRat_pos_iff','mkRat_pos_iff','(a : Int) {b : Nat} (hb : b≠0) : rlt rzero (normSigned a b) ↔ 0<a','by\n  '+scaled('Pos')),
 ('Rat.mkRat_neg_iff','mkRat_neg_iff','(a : Int) {b : Nat} (hb : b≠0) : rlt (normSigned a b) rzero ↔ a<0','by\n  '+scaled('Neg')),
 ('Rat.mkRat_pos','mkRat_pos','{a : Int} (ha : 0<a) {b : Nat} (hb : b≠0) : rlt rzero (normSigned a b)','by\n  '+posProof('Pos')),
 ('Rat.mkRat_neg','mkRat_neg','{a : Int} (ha : a<0) {b : Nat} (hb : b≠0) : rlt (normSigned a b) rzero','by\n  '+posProof('Neg'))],
'rat_signed_scale_le':[
 ('Rat.mkRat_nonneg_iff','mkRat_nonneg_iff','(a : Int) {b : Nat} (hb : b≠0) : rle rzero (normSigned a b) ↔ 0≤a','by\n  '+scaled('Nonneg')),
 ('Rat.mkRat_nonpos_iff','mkRat_nonpos_iff','(a : Int) {b : Nat} (hb : b≠0) : rle (normSigned a b) rzero ↔ a≤0','by\n  '+scaled('Nonpos')),
 ('Rat.mkRat_nonneg','mkRat_nonneg','{a : Int} (ha : 0≤a) (b : Nat) : rle rzero (normSigned a b)',unguarded('Nonneg')),
 ('Rat.mkRat_nonpos','mkRat_nonpos','{a : Int} (ha : a≤0) (b : Nat) : rle (normSigned a b) rzero',unguarded('Nonpos'))],
'rat_signed_canonical_zero':[
 ('Rat.divInt_eq_zero','divInt_eq_zero','{a b : Int} (b0 : b≠0) : divSigned a b=rzero ↔ a=0','by\n  constructor\n  · intro e\n    apply natAbsZero\n    have s := divAbsScale a b b0\n    have k : (divSigned a b).num.natAbs=0 := congrArg (fun z : Rat => z.num.natAbs) e\n    exact s.2.1.symm.trans ((congrArg (Nat.gcd a.natAbs b.natAbs * ·) k).trans (Nat.mul_zero _))\n  · intro e\n    '+divzero_backward('a','b','e','b0').replace('\n  ','\n    ')),
 ('Rat.divInt_ne_zero','divInt_ne_zero','{a b : Int} (b0 : b≠0) : divSigned a b≠rzero ↔ a≠0','by\n  constructor\n  · intro h e\n    apply h\n    '+divzero_backward('a','b','e','b0').replace('\n  ','\n    ')+'\n  · intro h e\n    apply h\n    apply natAbsZero\n    have s := divAbsScale a b b0\n    have k : (divSigned a b).num.natAbs=0 := congrArg (fun z : Rat => z.num.natAbs) e\n    exact s.2.1.symm.trans ((congrArg (Nat.gcd a.natAbs b.natAbs * ·) k).trans (Nat.mul_zero _))'),
 ('Rat.mk_num_ne_zero_of_ne_zero','mk_num_ne_zero_of_ne_zero','{q : Rat} {n d : Int} (hq : q≠rzero) (hqnd : q=divSigned n d) : n≠0','by\n  intro e\n  apply hq\n  apply hqnd.trans\n  by_cases hd : d=0\n  · subst d; exact divZero n\n  · '+divzero_backward('n','d','e','hd').replace('\n  ','\n    '))],
'rat_signed_abs_zero':[
 ('Rat.divInt_ne_zero_of_ne_zero','divInt_ne_zero_of_ne_zero','{n d : Int} (h : n≠0) (hd : d≠0) : divSigned n d≠rzero','by\n  intro e\n  apply h\n  apply natAbsZero\n  have s := divAbsScale n d hd\n  have k : (divSigned n d).num.natAbs=0 := congrArg (fun z : Rat => z.num.natAbs) e\n  exact (Replay.arithmetic n.natAbs (Nat.gcd n.natAbs d.natAbs) (divSigned n d).num.natAbs s.1 s.2.1).mpr k')],
'rat_signed_factor_dvd':[
 ('Rat.num_dvd','num_dvd','(a : Int) {b : Int} (b0 : b≠0) : idvd (divSigned a b).num a','by\n  have s := divAbsScale a b b0\n  exact absDvdToInt ((Replay.arithmetic a.natAbs b.natAbs (Nat.gcd a.natAbs b.natAbs) (divSigned a b).num.natAbs (divSigned a b).den s.2.1 s.2.2).1)'),
 ('Rat.den_dvd','den_dvd','(a b : Int) : idvd (Int.ofNat (divSigned a b).den) b','by\n  by_cases h : b=0\n  · exact ⟨0,h.trans (Int.mul_zero _).symm⟩\n  · have s := divAbsScale a b h\n    exact absDvdToInt ((Replay.arithmetic a.natAbs b.natAbs (Nat.gcd a.natAbs b.natAbs) (divSigned a b).num.natAbs (divSigned a b).den s.2.1 s.2.2).2)')],
'coprime_iff_gcd_one':[
 ('Rat.divInt_one','divInt_one','(n : Int) : divSigned n 1=rint n','normSignedCoprime n 1 (fun e => Nat.noConfusion e) ('+coprime_one('n')+')'),
 ('Rat.intCast_eq_divInt','intCast_eq_divInt','(z : Int) : rint z=divSigned z 1','(normSignedCoprime z 1 (fun e => Nat.noConfusion e) ('+coprime_one('z')+')).symm'),
 ('Rat.divInt_one_one','divInt_one_one',': divSigned 1 1=rone','normSignedCoprime 1 1 (fun e => Nat.noConfusion e) ('+coprime_one('(1 : Int)')+')'),
 ('Rat.neg_def','neg_def','(q : Rat) : rneg q=divSigned (Int.neg q.num) (Int.ofNat q.den)','by\n  have h : Nat.Coprime (Int.neg q.num).natAbs q.den := Eq.mpr (congrArg (fun x => Nat.Coprime x q.den) (absNeg q.num)) q.reduced\n  have e := (Replay.arithmetic (Int.neg q.num).natAbs q.den (Nat.gcd (Int.neg q.num).natAbs q.den) (gcdGraph _ _)).mp (reducedRealize _ _ h)\n  exact (normSignedCoprime (Int.neg q.num) q.den q.den_nz e).symm')]
}
helper=''
def write(path,text): path.write_text(text,encoding='utf8',newline='\n')
def audit(rows):
    entries=', '.join('(``'+name+', ``Peanlib.RatSignedNormalizeScope.'+alias+')' for name,alias,_,_ in rows)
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
    ext=repo/'.work'/'rat-signed-normalize'/'common'; ext.mkdir(exist_ok=True,parents=True)
    run(['--root=.','-o',str(base/'RatCoreBridge.olean'),'RatCoreBridge.lean'],repo/'survey'/'rat-core',[str(previous),mlpath],base/'bridge.log')
    peanis=Path(os.environ.get('PEANIS_ROOT',r'C:\Users\Med\peanis'))/'.lake'/'build'/'lib'/'lean'
    run(['--root=.','-o',str(ord/'RatOrderBridge.olean'),'RatOrderBridge.lean'],repo/'survey'/'rat-order',[str(base),str(previous),str(peanis),mlpath],ord/'bridge.log')
    run(['--root=.','-o',str(norm/'RatNormalizeBridge.olean'),'RatNormalizeBridge.lean'],repo/'survey'/'rat-normalize',[str(ord),str(base),str(previous),str(peanis),mlpath],norm/'bridge.log')
    run(['--root=.','-o',str(ext/'RatSignedNormalizeBridge.olean'),'RatSignedNormalizeBridge.lean'],root,[str(norm),str(ord),str(base),str(previous),str(peanis),mlpath],ext/'bridge.log')
    selected=sys.argv[1:]
    ledger=[]
    for suffix,rows in ports.items():
        if selected and suffix not in selected:continue
        d=root/'receipts'/suffix; e=d/'evidence.json'
        if not e.exists(): print('No PA receipt yet:',suffix,flush=True);continue
        build=repo/'.work'/'rat-signed-normalize'/suffix;build.mkdir(exist_ok=True,parents=True)
        alias='import RatSignedNormalizeBridge\nimport Arithmetic\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.RatSignedNormalizeScope\nopen Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge\n'+helper+'\n'
        types={}
        for name,aliasname,statement,proof in rows:
            typ,decl=explicit_alias(aliasname,statement,proof); types[name]=typ; alias+=decl
        alias+='end Peanlib.RatSignedNormalizeScope\n\n'+audit(rows)
        fresh='import ScopeExact\n\n'+audit(rows)+'\n'+'\n'.join('#print axioms Peanlib.RatSignedNormalizeScope.'+alias for _,alias,_,_ in rows)+'\n'
        write(d/'ScopeExact.lean',alias);write(d/'CheckScopeImport.lean',fresh)
        try:
            if not (os.environ.get('REUSE_CHECKED_REPLAY') and (build/'Replay.olean').exists() and (build/'Arithmetic.olean').exists()):
                run(['--root=.','-o',str(build/'Replay.olean'),'Replay.lean'],d,[],build/'replay.log')
                run(['--root=.','-o',str(build/'Arithmetic.olean'),'Arithmetic.lean'],d,[str(build)],build/'arithmetic.log')
            first=run(['--root=.','-o',str(build/'ScopeExact.olean'),'ScopeExact.lean'],d,[str(build),str(ext),str(norm),str(ord),str(base),str(peanis),str(previous),mlpath],build/'exact.log')
            second=run(['CheckScopeImport.lean'],d,[str(build),str(ext),str(norm),str(ord),str(base),str(peanis),str(previous),mlpath],build/'fresh.log')
            group=d/'GroupedImport.log'; write(group,second)
            for name,al,statement,_ in rows:
                if f'PA exact source type zero axioms: {name}' not in first or f'PA exact source type zero axioms: {name}' not in second:raise RuntimeError('Missing audit '+name)
                receipt=json.loads(e.read_text(encoding='utf8'))
                rel=lambda f:str(f.relative_to(repo)).replace('\\','/')
                ledger.append({'source':name,'sourceKind':'theorem','encodingRoute':'rat-signed-gcd-normalization-graph','arithmeticStatement':json.loads((d/'arithmetic.json').read_text(encoding='utf8'))['statement'],'bridge':'Peanlib.RatSignedNormalizeScope.'+al,'bridgeFile':rel(d/'ScopeExact.lean'),'bridgeSHA256':sha(d/'ScopeExact.lean'),'bridgeKernelChecked':True,'bridgeAxioms':[],'paCertificate':{'evidence_path':rel(e),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':{'theorem':'Peanlib.RatSignedNormalizeScope.'+al,'comparison_path':rel(d/'ScopeExact.lean'),'comparison_sha256':sha(d/'ScopeExact.lean'),'fresh_import_path':rel(d/'CheckScopeImport.lean'),'fresh_import_sha256':sha(d/'CheckScopeImport.lean'),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[]}}})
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
                run(['CheckScopeDirect.lean'],d,[str(build),str(ext),str(norm),str(ord),str(base),str(peanis),str(previous),mlpath],build/'direct.log')
                for name,*_ in direct:
                    entry=next(e for e in ledger if e['source']==name); entry['paCertificate']['exact_import'].update(fresh_check_kind='raw_source_declaration',fresh_import_path=rel(directFile),fresh_import_sha256=sha(directFile))
            print(suffix,':',len(rows),'exact ports checked',flush=True)
        except Exception as exc: print(suffix,'FAILED:',exc,flush=True)
    for entry in ledger:
        entry['bridgeDependencies']=[{'path':str(p.relative_to(repo)).replace(chr(92),'/'),'sha256':sha(p),'axioms':[]} for p in [root/'RatSignedNormalizeBridge.lean',repo/'survey'/'rat-normalize'/'RatNormalizeBridge.lean',repo/'survey'/'rat-order'/'RatOrderBridge.lean',repo/'survey'/'rat-core'/'RatCoreBridge.lean',repo/'survey'/'pnat-gcd'/'GraphHost.lean']]
    name='ledger.json' if not selected else 'ledger-'+'-'.join(selected)+'.json'
    write(root/name,json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':ledger},indent=2,ensure_ascii=False)+'\n')
    print('Exact checked:',len(ledger),flush=True)
if __name__=='__main__':main()