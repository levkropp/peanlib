//! M16 research-only: actual slean Worker with immutable stock-matched loader
#![forbid(unsafe_code)]
use std::{cell::{Cell, RefCell}, collections::{HashMap, HashSet}, time::Instant};
use slean_kernel::{EnvLoader,Loading,env::Env,nbe::{Worker,WorkerBuffers}};
use slean_olean::ndjson::{alpha_research::baseline_research::{BlockClass,FixedBaselineSession,BaselinePartition},restricted::NamePart};
use slean_term::{decl::{ConstantInfo,ExportDecl},*};
// Exact independently stock-exported direct proof fixture, not a caller
// provided baseline or authorization. This experiment rechecks it only.
const EXPECTED: &[u8] = include_bytes!("m16_direct_proof.ndjson");
#[derive(Default)]
struct FixedLoader {
    stock: HashMap<NameId,ConstantInfo>,
    target: Option<NameId>,
    absent_target: Cell<usize>,
    probe: Cell<Option<NameId>>,
    optional_absent: RefCell<HashSet<NameId>>,
    loaded: RefCell<HashSet<NameId>>,
    asked_values: RefCell<HashSet<NameId>>,
    denied: RefCell<Vec<NameId>>,
    failed: Cell<bool>,
    native: Cell<bool>,
    events: RefCell<Vec<String>>,
    loads: Cell<usize>,
    values: Cell<usize>,
}
impl FixedLoader {
    fn from_partition(plan:&BaselinePartition) -> Result<(Self,usize),String> {
        let mut this=Self::default();
        let target=plan.target(); this.target=Some(target);
        let mut index=None;
        let decls=&plan.export().decls;
        let mut allocated=HashSet::new();
        plan.export().store.for_each_expr(|id,_|{allocated.insert(id);});
        for b in plan.blocks(){
            let d=decls.get(b.decl_index()).ok_or("missing block")?;
            match b.class(){
                BlockClass::StockMatched=>{
                    for c in d.constants(){
                        if c.name()==target || !b.names().contains(&c.name()) ||
                          c.exprs().any(|e| !allocated.contains(&e)) ||
                          this.stock.insert(c.name(),c).is_some(){
                            return Err("stock row identity mismatch or invalid reference".into());
                        }
                    }
                }
                BlockClass::NewConstant=>{
                    if b.names()!=[target] || index.replace(b.decl_index()).is_some(){
                        return Err("only the fixed target may be new".into());
                    }
                    match d {
                        ExportDecl::Constant(ConstantInfo::Thm(v)) if v.cval.name==target &&
                            v.value!=ExprId::NONE && v.cval.level_params.is_empty() => (),
                        _=>return Err("new target is not one closed-universe theorem".into()),
                    }
                }
                _=>return Err("new inductive unsupported".into()),
            }
        }
        if this.stock.len()!=155{return Err("unexpected fixed fixture dependency count".into());}
        Ok((this,index.ok_or("target missing")?))
    }
    fn fail(&self,n:NameId)->String {
        self.failed.set(verified_policy::sticky_failure(self.failed.get(),true));
        self.denied.borrow_mut().push(n);
        "outside exact fixed baseline or unmatched value request".to_owned()
    }
}
impl EnvLoader for FixedLoader {
    fn research_exact_value_keys(&self) -> bool { true }
    fn research_optional_probe(&self, name:Option<NameId>){
        self.events.borrow_mut().push(match name {Some(n)=>format!("P {}",n.0),None=>"P -".into()});
        self.probe.set(name)
    }
    fn research_missing_lookup(&self,name:NameId){
        // The target's only permitted absence is its check-header freshness
        // lookup; exact M11 closure already rejects target references.
        self.events.borrow_mut().push(format!("M {}",name.0));
        if verified_policy::missing_denied(name.0,self.target.expect("fixed target").0) {let _=self.fail(name);}
    }
    fn load(&self,name:NameId,local:&mut Local<'_>)->Result<Option<ConstantInfo>,String>{
        self.events.borrow_mut().push(format!("L {}",name.0));
        self.loads.set(self.loads.get()+1);
        match verified_policy::load_choice(name.0,self.target.expect("fixed target").0,self.stock.contains_key(&name),self.probe.get().map(|n|n.0)) {
            verified_policy::TARGET_ABSENT => {self.absent_target.set(self.absent_target.get()+1); return Ok(None)},
            verified_policy::OPTIONAL_ABSENT => {self.optional_absent.borrow_mut().insert(name);return Ok(None)},
            verified_policy::STOCK => (),
            _ => {return Err(self.fail(name))},
        }
        let mut c=self.stock.get(&name).ok_or_else(||{eprintln!("missing authorized name {} ({name:?})",local.name_to_string(name));self.fail(name)})?.clone();
        if c.name()!=name {return Err(self.fail(name))}
        self.loaded.borrow_mut().insert(name);
        match &mut c{
            ConstantInfo::Defn(v)=>v.value=ExprId::NONE,
            ConstantInfo::Thm(v)=>v.value=ExprId::NONE,
            _=>(),
        }
        Ok(Some(c))
    }
    fn value(&self,name:NameId,_:&mut Local<'_>)->Result<ExprId,String>{
        self.events.borrow_mut().push(format!("V {}",name.0));
        self.values.set(self.values.get()+1);
        let v=self.stock.get(&name).and_then(|c|c.value()).filter(|v|*v!=ExprId::NONE);
        if !verified_policy::value_choice(self.loaded.borrow().contains(&name),v.is_some()){
            return Err(self.fail(name))
        }
        let v=v.ok_or_else(||self.fail(name))?;
        self.asked_values.borrow_mut().insert(name);
        Ok(v)
    }
    fn serial(&self,_:NameId)->Option<u64>{None} // no inter-session trust
    fn eval_native(&self,_:NameId,_:bool,_:&Local<'_>)->Result<slean_kernel::NativeValue,slean_kernel::NativeError>{
        self.events.borrow_mut().push("N".into());
        self.native.set(true);
        Err(slean_kernel::NativeError::Unavailable("native reduction forbidden".into()))
    }
}
// Independent semantic read-set walk of actual Frozen nodes, not the
// optimized range/support computation. Validates concrete source metadata
// for this fixed arena. Does not validate newly generated overlay nodes.
fn audit_frozen_support(store:&Frozen)->Result<(),String>{
    let mut rows:HashMap<ExprId,HashSet<u32>>=HashMap::new();
    let mut pending=Vec::new();
    store.for_each_expr(|id,n|pending.push((id,n.clone())));
    let mut closed=0usize;let mut cached=0usize;let mut max_range=0u32;
    // Allocated rows are children-first in this fixed decoder. If not,
    // fail instead of fabricating metadata.
    for (id,n) in pending{
        let get=|e|rows.get(&e).cloned().ok_or("support child not read yet");
        let union=|mut a:HashSet<u32>,b:HashSet<u32>|{a.extend(b);a};
        let under=|s:HashSet<u32>|s.into_iter().filter_map(|i|i.checked_sub(1)).collect::<HashSet<u32>>();
        let read=match n.shape(){
            Shape::BVar(i)=>HashSet::from([i]),
            Shape::App(f,a)=>union(get(f)?,get(a)?),
            Shape::Lam(t,b)|Shape::Pi(t,b)=>union(get(t)?,under(get(b)?)),
            Shape::Let(t,v)=>union(union(get(t)?,get(v)?),under(get(store.let_body(id))?)),
            Shape::Proj(_,x)|Shape::MData(_,x)=>get(x)?,
            Shape::FVar(_)|Shape::MVar(_)=>return Err("forbidden source variable".into()),
            _=>HashSet::new(),
        };
        let r=read.iter().max().map_or(0,|i|i.saturating_add(1));
        if n.loose_bvar_range()!=r || n.is_closed()!=(r==0){return Err(format!("raw support range mismatch {id:?}"))}
        if let Some(m)=n.support_mask(){
            if read.iter().any(|i|*i>=32){return Err("mask overflow".into())}
            let expected=read.iter().fold(0u32,|m,i|m|(1u32<<i));
            if m!=expected {return Err(format!("raw support mask mismatch {id:?}"))}
            cached+=1;
        }
        closed+=usize::from(r==0);max_range=max_range.max(r);
        if rows.insert(id,read).is_some(){return Err("duplicate arena row".into())}
    }
    println!("frozen-support-audit allocated={} closed={} stored_exact_masks={} max_range={}",rows.len(),closed,cached,max_range);
    Ok(())
}
fn real_check(candidate:&[u8])->Result<(),String>{
    let t=Instant::now();
    let target=[NamePart::Str("PAFresh".into()),NamePart::Str("directProof".into())];
    let session=FixedBaselineSession::expanded_replay_with_rules()?;
    let plan=session.partition(candidate,EXPECTED,&target)?;
    audit_frozen_support(&plan.export().store)?;
    let (loader,k)=FixedLoader::from_partition(&plan)?;
    let setup=t.elapsed().as_secs_f64()*1000.0;
    let env=Env::new();
    let loading=Loading::new(loader);
    let t=Instant::now();
    let mut worker=Worker::<true,false,FixedLoader>::with_loader(&plan.export().store,&env,WorkerBuffers::new(),&loading);
    worker.count_unfolds();
    let result=worker.check(&plan.export().decls,k);
    let counts=worker.take_unfolds();
    let total_unfolds: u64=counts.iter().flat_map(|(xs,_)|xs.iter().map(|(_,n)|*n)).sum();
    let distinct_unfolds:usize=counts.iter().map(|(xs,_)|xs.len()).sum();
    let l=loading.loader();
    let loads=l.loads.get();let values=l.values.get();
    let denied=l.denied.borrow();let seen=l.loaded.borrow();let asked=l.asked_values.borrow();
    println!("matched={} target_index={} setup_ms={:.3} check_ms={:.3} loads={} loaded_distinct={} values={} value_distinct={} unfold_distinct={} total_unfolds={} target_absence_checks={} optional_builtin_absent={} denied={:?} native={}",l.stock.len(),k,setup,t.elapsed().as_secs_f64()*1000.0,loads,seen.len(),values,asked.len(),distinct_unfolds,total_unfolds,l.absent_target.get(),l.optional_absent.borrow().len(),*denied,l.native.get());
    if l.failed.get()!=!denied.is_empty(){return Err("inconsistent sticky failure".into())}
    if !verified_policy::registration_choice(result.is_ok(),l.failed.get(),l.native.get(),!l.stock.contains_key(&plan.target())) {
        eprintln!("worker response {result:?}");return Err("verified registration gate denied".into())
    }
    result.map_err(|e|format!("actual worker rejected: {e:?}"))?;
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
    println!("accepted and registered exact fixed direct theorem through actual restricted NBE loader; 156 entries");
    println!("overlay-readback-counts {:?} worker-readback-counts {:?}",Local::research_identity_counts(),slean_kernel::nbe::research_readback_counts());
    // Reproducible exact source-worker event trace, independently replayed by
    // stock Lean against the source-shaped authority policy.
    println!("TRACE START");
    println!("T {}",plan.target().0);
    let mut auth:Vec<_>=l.stock.values().collect();
    auth.sort_by_key(|c|c.name().0);
    for c in auth {
        let has=c.value().is_some_and(|v|v!=ExprId::NONE);
        println!("A {} {}",c.name().0,if has {1}else{0});
    }
    for event in l.events.borrow().iter(){println!("{event}")}
    println!("TRACE END");

    Ok(())
}
fn main(){
    let args:Vec<_>=std::env::args().collect();
    assert!(args.len()<=2);
    let candidate=if let Some(path)=args.get(1){std::fs::read(path).unwrap()}else{EXPECTED.to_vec()};
    real_check(&candidate).unwrap();
    // Independent gate checks: no forged value before load, no native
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
    let mut bad=EXPECTED.to_vec();bad[20]^=1;
    assert!(real_check(&bad).is_err());
    println!("mutated expected bytes rejected");
    let mut local=Local::new(&plan.export().store);
    let a=local.mk_name_from_dotted("M20Research.synthetic.a");
    let b=local.mk_name_from_dotted("M20Research.synthetic.b");
    assert!(a.is_local()&&b.is_local()&&a!=b);
    let t=local.mk_sort(LevelId::ZERO);
    let x=local.mk_bvar(0);
    let la=local.mk_lam(a,t,x,BinderInfo::Default);
    let lb=local.mk_lam(b,t,x,BinderInfo::Default);
    assert!(la.is_local()&&lb.is_local()&&la!=lb);
    assert_eq!(local.mk_lam(a,t,x,BinderInfo::Default),la);
    let app=local.mk_app(la,lb);
    assert_eq!(local.expr_view(app),ExprView::App(la,lb));
    let prior=local.expr_view(la);
    for i in 0..1000u32 { let e=local.mk_bvar(i+1);assert_eq!(local.expr_view(e),ExprView::BVar(i+1)); }
    assert_eq!(local.expr_view(la),prior);
    local.clear_terms();
    let t=local.mk_sort(LevelId::ZERO);let x=local.mk_bvar(0);
    let next=local.mk_lam(b,t,x,BinderInfo::Default);
    assert_eq!(local.expr_view(next),ExprView::Lam(b,t,x,BinderInfo::Default));
    println!("synthetic overlay distinct binder names, repeat identity, arena growth, clear/new readback passed");
    let mut table=IdTable::with_capacity(0);
    let mut descriptors:Vec<u64>=Vec::new();
    for d in 0..1000u64 {
        let slot=table.find_or_vacant(7,|i|descriptors[i as usize]==d).unwrap_err();
        let i=descriptors.len() as u32;descriptors.push(d);table.insert_at(slot,7,i);
    }
    for d in 0..1000u64 {
        assert_eq!(table.find_or_vacant(7,|i|descriptors[i as usize]==d),Ok(d as u32));
    }
    assert!(table.find_or_vacant(7,|i|descriptors[i as usize]==9999).is_err());
    println!("actual IdTable 1000 forced-hash collisions and growth preserved exact identity");


    assert_eq!(verified_policy::arena_choice(usize::MAX,usize::MAX),(0,0));
    assert_eq!(verified_policy::arena_choice(64,64),(2,128));
    assert_eq!(verified_policy::arena_choice(63,64),(1,63));
    let a=1u32;let slot=verified_policy::decl_cache_slot(a);
    let b=(2..100000u32).find(|n|verified_policy::decl_cache_slot(*n)==slot).unwrap();
    assert!(!verified_policy::decl_cache_hit(a,b,true));
    assert!(!verified_policy::decl_cache_hit(a,a,false));
    assert!(verified_policy::decl_cache_hit(a,a,true));
    println!("verified arena overflow and declaration-cache collision tests passed");
    assert!(verified_policy::eval_closed_hit(42,8,42,8));
    assert!(!verified_policy::eval_closed_hit(42,8,42,9));
    assert!(!verified_policy::eval_closed_hit(u32::MAX,0,u32::MAX,0));
    assert!(verified_policy::eval_open_hit(42,7,8,42,7,8));
    assert!(!verified_policy::eval_open_hit(42,7,8,42,9,8));
    assert!(!verified_policy::eval_open_hit(42,7,8,42,7,9));
    assert!(!verified_policy::inst_hit(42,7,42,8));
    assert!(!verified_policy::inst_hit(u32::MAX,0,u32::MAX,0));
    assert_eq!(verified_policy::deq_pair(17,8),verified_policy::deq_pair(8,17));
    println!("verified actual eval/inst exact cache key and sentinel regressions passed");
}



