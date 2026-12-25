from pathlib import Path
p=Path("engines/slean-kernel/src/loader.rs");s=p.read_text("utf-8-sig")
needle="    fn research_optional_probe(&self, _name: Option<NameId>) {}"
assert s.count(needle)==1
s=s.replace(needle,needle+"\n\n    /// Research-only observer: a semantic declaration lookup of a missing cached name.\n    fn research_missing_lookup(&self, _name: NameId) {}")
p.write_text(s,"utf-8")
p=Path("engines/slean-kernel/src/nbe/mod.rs");s=p.read_text("utf-8-sig")
old="""        match self.loaded_consts.get(&n) {
            Some(c) => *c,
            None => {
                self.missed.borrow_mut().push(n);
                None
            }
        }"""
new="""        match self.loaded_consts.get(&n) {
            Some(Some(c)) => Some(*c),
            Some(None) => {
                if let Some(loading) = self.loading {
                    loading.loader().research_missing_lookup(n);
                }
                None
            }
            None => {
                if let Some(loading) = self.loading {
                    loading.loader().research_missing_lookup(n);
                }
                self.missed.borrow_mut().push(n);
                None
            }
        }"""
assert s.count(old)==1
p.write_text(s.replace(old,new),"utf-8")
p=Path("engines/slean-kernel/examples/m16_fixed_loader.rs");s=p.read_text("utf-8-sig")
s=s.replace("fn research_optional_probe(&self, name:Option<NameId>){self.probe.set(name)}","""fn research_optional_probe(&self, name:Option<NameId>){self.probe.set(name)}
    fn research_missing_lookup(&self,name:NameId){
        // The target's only permitted absence is its check-header freshness
        // lookup; exact M11 closure already rejects target references.
        if Some(name)!=self.target {let _=self.fail(name);}
    }""")
s=s.replace("name.0 >= (1u32 << 31)","name.0 & LOCAL_BIT != 0")
s=s.replace("let l=loading.loader();","""let l=loading.loader();""")
old="""    result.map_err(|e|format!("actual worker rejected: {e:?}"))?;
    println!("accepted exact fixed direct theorem through actual restricted NBE loader");"""
new="""    result.map_err(|e|format!("actual worker rejected: {e:?}"))?;
    // Registration is separate, and possible only after actual Worker success,
    // exact fixed partition and every loader gate. All actual records retain
    // original candidate-store IDs; that frozen arena remains alive.
    let ExportDecl::Constant(target_record)=&plan.export().decls[k] else {return Err("missing theorem".into())};
    let mut registered=Env::new();
    for c in l.stock.values(){
        if !registered.add(c.clone(),0){return Err("duplicate stock name".into())}
    }
    if !registered.add(target_record.clone(),1){return Err("target registration failed".into())}
    let target_entry=registered.get(plan.target()).ok_or("registered target absent")?;
    if target_entry.info != target_record || target_entry.order!=1{return Err("registered target mismatch".into())}
    if registered.add(target_record.clone(),2){return Err("target duplicate unexpectedly accepted".into())}
    assert_eq!(registered.len(),156);
    println!("accepted and registered exact fixed direct theorem through actual restricted NBE loader; 156 entries");"""
assert s.count(old)==1
s=s.replace(old,new)
# Strong direct gate negative tests separate from actual proof:
old="""    let mut bad=EXPECTED.to_vec();bad[20]^=1;"""
new="""    // Independent gate checks: no forged value before load, no native
    // evaluator, no arbitrary generated-local absence outside probe, no
    // authorization for the target as a proof dependency.
    let session=FixedBaselineSession::expanded_replay_with_rules().unwrap();
    let parts=[NamePart::Str("PAFresh".into()),NamePart::Str("directProof".into())];
    let plan=session.partition(EXPECTED,EXPECTED,&parts).unwrap();
    let (loader,_)=FixedLoader::from_partition(&plan).unwrap();
    let baseline_value=loader.stock.values().find(|c|c.value().is_some()).unwrap().name();
    let mut local=Local::new(&plan.export().store);
    assert!(loader.value(baseline_value,&mut local).is_err());
    assert!(loader.value(plan.target(),&mut local).is_err());
    assert!(loader.eval_native(plan.target(),false,&local).is_err());
    loader.research_missing_lookup(NameId(LOCAL_BIT|12345));
    assert!(loader.denied.borrow().len()>=3);assert!(loader.native.get());
    println!("value-before-load, target value, unknown semantic lookup and native evaluation denied");
    let mut bad=EXPECTED.to_vec();bad[20]^=1;"""
assert s.count(old)==1
s=s.replace(old,new)
p.write_text(s,"utf-8")

