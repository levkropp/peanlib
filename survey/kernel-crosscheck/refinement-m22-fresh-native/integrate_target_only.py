from pathlib import Path
p=Path("engines/slean-olean/src/ndjson/baseline_research.rs");s=p.read_text("utf8")
anchor="const FIXED_BASELINE: &[u8] = include_bytes!(\"baseline_zero_add.ndjson\");"
assert s.count(anchor)==1
s=s.replace(anchor,anchor+'''
// Independent stock target-only proposition authority. This exact export
// contains the definition AuthorizedPAFresh.statement and its stock proof
// of exact formula identity, never the candidate theorem or certificate.
const DIRECT_TARGET_AUTH: &[u8] = include_bytes!("direct_target_authority.ndjson");
''')
anchor="""    pub fn declaration_count(&self) -> usize {
        self.fixed.len()
    }"""
assert s.count(anchor)==1
s=s.replace(anchor,anchor+'''
    /// M22 research: authorize ONLY the immutable proposition and fixed
    /// target name. Candidate bytes are untrusted arbitrary canonical NDJSON;
    /// all baseline declarations are exact matched, and the one new theorem
    /// must still be checked by the actual restricted worker.
    pub fn partition_direct_target_only(&self,candidate:&[u8])->R<BaselinePartition>{
        let proof_name=[NamePart::Str("AuthorizedPAFresh".into()),NamePart::Str("exact_statement".into())];
        let target=[NamePart::Str("PAFresh".into()),NamePart::Str("directProofFresh".into())];
        let auth=restricted::read_bound(DIRECT_TARGET_AUTH,DIRECT_TARGET_AUTH,&proof_name)?;
        let authority_audit=audit_order(&auth)?;
        let mut canonical=self.canonical.clone();
        let authority_ty={
            let mut local=Local::new(&mut canonical,&auth.export.store);
            let mut matched=HashSet::new();
            let mut proposition=None;
            for (a,d) in authority_audit.iter().zip(auth.export.decls.iter()){
                let exact=exact_block(&mut local,d)?;
                for &n in &a.names{
                    let cn=local.n(n)?;
                    if let Some(fixed)=self.fixed.get(&cn){
                        if *fixed!=exact{return Err("authority differs from exact stock baseline".into())}
                        matched.insert(n);
                    }
                }
                if let ExportDecl::Constant(ConstantInfo::Defn(v))=d {
                    if same_simple_name(&auth.export.store,v.cval.name,&["AuthorizedPAFresh","statement"]){
                        if proposition.is_some()||!v.cval.level_params.is_empty()||
                            v.safety!=DefinitionSafety::Safe||
                            auth.export.store.expr_view(v.cval.ty)!=ExprView::Sort(LevelId::ZERO){
                            return Err("invalid fixed proposition authority".into())
                        }
                        proposition=Some(v.value);
                    }
                }
            }
            let prop=proposition.ok_or("fixed proposition authority absent")?;
            // Every constant named by the fixed proposition itself has an
            // exact M11 stock declaration. No authority-local definition can
            // sneak into candidate target under a name only.
            let mut todo=vec![prop];let mut seen=HashSet::new();
            while let Some(e)=todo.pop(){
                if !seen.insert(e){continue}
                let view=auth.export.store.expr_view(e);
                match view {
                    ExprView::Const(n,_) | ExprView::Proj(n,_,_) if !matched.contains(&n)=>
                        return Err("fixed target references nonstock authority".into()),
                    _=>(),
                }
                todo.extend(view.subterms().into_iter().flatten());
            }
            local.e(prop)?
        };
        // Structural decode, canonical reencode and graph validation only.
        // candidate==candidate is NOT authentication; proposition authority
        // comes exclusively from independently stock-compiled DIRECT_TARGET_AUTH.
        let bound=restricted::read_bound(candidate,candidate,&target)?;
        let candidate_ty={
            let mut local=Local::new(&mut canonical,&bound.export.store);
            let mut found=None;
            for d in &bound.export.decls{
                if let ExportDecl::Constant(ConstantInfo::Thm(v))=d {
                    if v.cval.name==bound.target{
                        if found.is_some()||!v.cval.level_params.is_empty()||
                            v.all.as_slice()!=[bound.target]{
                            return Err("invalid target declaration shape".into())
                        }
                        found=Some(local.e(v.cval.ty)?);
                    }
                }
            }
            found.ok_or("candidate theorem absent")?
        };
        if candidate_ty!=authority_ty{return Err("candidate proposition differs from fixed authorized target".into())}
        partition_bound(canonical,&self.fixed,bound)
    }
''')
needle="""fn partition_using(
    mut canonical: Canonical,"""
assert s.count(needle)==1
s=s.replace(needle,"""fn same_simple_name(t:&Frozen,mut n:NameId,parts:&[&str])->bool{
    for p in parts.iter().rev(){
        match t.name_view(n){
            NameView::Str(parent,s) if t.str(s)==*p=>n=parent,
            _=>return false,
        }
    }
    n==NameId::ANONYMOUS
}
fn partition_using(
    canonical: Canonical,""")
old="""    let bound = restricted::read_bound(candidate, expected, target)?;
    let audit = audit_order(&bound)?;"""
assert s.count(old)==1
s=s.replace(old,"""    let bound = restricted::read_bound(candidate, expected, target)?;
    partition_bound(canonical,fixed,bound)
}
fn partition_bound(mut canonical:Canonical,fixed:&FixedManifest,bound:BoundExport)->R<BaselinePartition>{
    let audit = audit_order(&bound)?;""")
p.write_text(s,"utf8")
# Copy actual M20 worker and remove its historical whole candidate authority.
p=Path("engines/slean-kernel/examples/m20_exact_overlay.rs");s=p.read_text("utf8")
s=s.replace('const EXPECTED: &[u8] = include_bytes!("m16_direct_proof.ndjson");',"// No embedded candidate proof or candidate-byte authorization in this worker.")
s=s.replace('let target=[NamePart::Str("PAFresh".into()),NamePart::Str("directProof".into())];\n    let session=FixedBaselineSession::expanded_replay_with_rules()?;\n    let plan=session.partition(candidate,EXPECTED,&target)?;', 'let session=FixedBaselineSession::expanded_replay_with_rules()?;\n    let plan=session.partition_direct_target_only(candidate)?;')
assert "partition_direct_target_only" in s
s=s.replace("accepted and registered exact fixed direct theorem through actual restricted NBE loader; 156 entries","accepted and registered NEW direct theorem through exact target-only authority and actual restricted NBE loader; 156 entries")
i=s.index("fn main(){")
s=s[:i]+'''fn main(){
    let args:Vec<_>=std::env::args().collect();
    if args.len()!=2 {
        eprintln!("usage: m22_fresh_worker <untrusted candidate.ndjson>");
        std::process::exit(2);
    }
    let candidate=std::fs::read(&args[1]).expect("read untrusted candidate");
    match real_check(&candidate) {
        Ok(())=>println!("TARGET-ONLY actual accepted"),
        Err(e)=>{eprintln!("TARGET-ONLY rejected: {e}");std::process::exit(1)}
    }
}
'''
s=s.replace("restricted::NamePart","restricted::NamePart") # remove unused import separately if needed
Path("engines/slean-kernel/examples/m22_fresh_worker.rs").write_text(s,"utf8")

