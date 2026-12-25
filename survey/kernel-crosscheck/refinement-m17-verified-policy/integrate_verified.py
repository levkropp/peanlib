from pathlib import Path
# All source changes isolated after M16. Use same compiled verified rlib.
p=Path("engines/slean-kernel/src/loader.rs");s=p.read_text("utf-8-sig")
old="""            let i = b.used.get();
            if i < b.slots.len() {
                b.used.set(i + 1);
                let slot = &b.slots[i];
                // A slot is filled once: `used` moved past it.
                return match slot.set(c) {
                    Ok(()) => slot.get().expect("the slot just filled"),
                    Err(_) => unreachable!("a used slot"),
                };
            }
            let n = b.slots.len() * 2;
            b = b.next.get_or_init(|| Box::new(Block::new(n)));"""
new="""            match verified_policy::arena_choice(b.used.get(), b.slots.len()) {
                (1, i) => {
                    b.used.set(i + 1);
                    let slot = &b.slots[i];
                    // A slot is filled once: `used` moved past it.
                    return match slot.set(c) {
                        Ok(()) => slot.get().expect("the slot just filled"),
                        Err(_) => unreachable!("a used slot"),
                    };
                }
                (2, n) => b = b.next.get_or_init(|| Box::new(Block::new(n))),
                _ => panic!("invalid or exhausted constant arena"),
            }"""
assert s.count(old)==1
p.write_text(s.replace(old,new),"utf-8")
p=Path("engines/slean-kernel/src/nbe/mod.rs");s=p.read_text("utf-8-sig")
old="let slot = (n.0.wrapping_mul(0x9e37_79b9) >> (32 - DECL_CACHE.ilog2())) as usize;"
new="const _: () = assert!(DECL_CACHE == 4096);\n        let slot = verified_policy::decl_cache_slot(n.0);"
assert s.count(old)==1
s=s.replace(old,new)
old="            && name == n.0"
new="            && verified_policy::decl_cache_hit(n.0, name, true)"
assert s.count(old)==1
p.write_text(s.replace(old,new),"utf-8")
p=Path("engines/slean-kernel/examples/m16_fixed_loader.rs");s=p.read_text("utf-8-sig")
s=s.replace("m16_direct_proof.ndjson","m16_direct_proof.ndjson")
s=s.replace("denied: RefCell<Vec<NameId>>,","denied: RefCell<Vec<NameId>>,\n    failed: Cell<bool>,")
s=s.replace("self.denied.borrow_mut().push(n);","self.failed.set(verified_policy::sticky_failure(self.failed.get(),true));\n        self.denied.borrow_mut().push(n);")
s=s.replace("if Some(name)!=self.target {let _=self.fail(name);}","if verified_policy::missing_denied(name.0,self.target.expect(\"fixed target\").0) {let _=self.fail(name);}")
old="""if Some(name)==self.target {self.absent_target.set(self.absent_target.get()+1); return Ok(None)}
        if self.probe.get()==Some(name) && !self.stock.contains_key(&name) && name.0 & LOCAL_BIT != 0 {
            self.optional_absent.borrow_mut().insert(name);
            return Ok(None);
        }"""
new="""match verified_policy::load_choice(name.0,self.target.expect("fixed target").0,self.stock.contains_key(&name),self.probe.get().map(|n|n.0)) {
            verified_policy::TARGET_ABSENT => {self.absent_target.set(self.absent_target.get()+1); return Ok(None)},
            verified_policy::OPTIONAL_ABSENT => {self.optional_absent.borrow_mut().insert(name);return Ok(None)},
            verified_policy::STOCK => (),
            _ => {return Err(self.fail(name))},
        }"""
assert s.count(old)==1
s=s.replace(old,new)
old="""        if !self.loaded.borrow().contains(&name){return Err(self.fail(name))}
        let v=self.stock.get(&name).and_then(|c|c.value()).filter(|v|*v!=ExprId::NONE)
            .ok_or_else(||self.fail(name))?;"""
new="""        let v=self.stock.get(&name).and_then(|c|c.value()).filter(|v|*v!=ExprId::NONE);
        if !verified_policy::value_choice(self.loaded.borrow().contains(&name),v.is_some()){
            return Err(self.fail(name))
        }
        let v=v.ok_or_else(||self.fail(name))?;"""
assert s.count(old)==1
s=s.replace(old,new)
old="""    if !denied.is_empty()||l.native.get(){eprintln!("worker response {result:?}");return Err("actual worker requested outside authority".into())}
    result.map_err(|e|format!("actual worker rejected: {e:?}"))?;"""
new="""    if l.failed.get()!=!denied.is_empty(){return Err("inconsistent sticky failure".into())}
    if !verified_policy::registration_choice(result.is_ok(),l.failed.get(),l.native.get(),!l.stock.contains_key(&plan.target())) {
        eprintln!("worker response {result:?}");return Err("verified registration gate denied".into())
    }
    result.map_err(|e|format!("actual worker rejected: {e:?}"))?;"""
assert s.count(old)==1
s=s.replace(old,new)
s=s.replace('println!("mutated expected bytes rejected");','''println!("mutated expected bytes rejected");
    assert_eq!(verified_policy::arena_choice(usize::MAX,usize::MAX),(0,0));
    assert_eq!(verified_policy::arena_choice(64,64),(2,128));
    assert_eq!(verified_policy::arena_choice(63,64),(1,63));
    let a=1u32;let slot=verified_policy::decl_cache_slot(a);
    let b=(2..100000u32).find(|n|verified_policy::decl_cache_slot(*n)==slot).unwrap();
    assert!(!verified_policy::decl_cache_hit(a,b,true));
    assert!(!verified_policy::decl_cache_hit(a,a,false));
    assert!(verified_policy::decl_cache_hit(a,a,true));
    println!("verified arena overflow and declaration-cache collision tests passed");''')
Path("engines/slean-kernel/examples/m17_verified_loader.rs").write_text(s,"utf-8")

