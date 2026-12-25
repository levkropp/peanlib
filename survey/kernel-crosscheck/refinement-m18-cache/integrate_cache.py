from pathlib import Path
p=Path("engines/slean-kernel/src/loader.rs");s=p.read_text("utf-8-sig")
anchor="    fn research_missing_lookup(&self, _name: NameId) {}"
assert s.count(anchor)==1
s=s.replace(anchor,anchor+"\n\n    /// Restrict all memo keys to exact current-session value IDs.\n    fn research_exact_value_keys(&self) -> bool { false }")
p.write_text(s,"utf-8")
p=Path("engines/slean-kernel/src/nbe/same.rs");s=p.read_text("utf-8-sig")
old='if std::env::var_os("SLEAN_RESEARCH_IDENTITY_KEY").is_some() { return Ok(v); }'
assert s.count(old)==1
s=s.replace(old,'if self.loading.is_some_and(|l| l.loader().research_exact_value_keys()) { return Ok(v); }')
p.write_text(s,"utf-8")
p=Path("engines/slean-kernel/src/nbe/eval.rs");s=p.read_text("utf-8-sig")
for old,new in [
 ("c.0 == e.0 && c.1 == sub.0","verified_policy::eval_closed_hit(e.0,sub.0,c.0,c.1)"),
 ("c.0 == e.0 && c.1 == env.0 && c.2 == sub.0","verified_policy::eval_open_hit(e.0,env.0,sub.0,c.0,c.1,c.2)"),
 ("c.0 == clo.0 && c.1 == x.0","verified_policy::inst_hit(clo.0,x.0,c.0,c.1)"),
]:
 assert s.count(old)==1,old;s=s.replace(old,new)
p.write_text(s,"utf-8")
p=Path("engines/slean-kernel/src/nbe/conv.rs");s=p.read_text("utf-8-sig")
old="    if a.0 <= b.0 { (a.0, b.0) } else { (b.0, a.0) }"
assert s.count(old)==1
s=s.replace(old,"    verified_policy::deq_pair(a.0,b.0)")
p.write_text(s,"utf-8")
p=Path("engines/slean-kernel/examples/m17_verified_loader.rs");s=p.read_text("utf-8-sig")
anchor="impl EnvLoader for FixedLoader {"
assert s.count(anchor)==1
s=s.replace(anchor,anchor+"\n    fn research_exact_value_keys(&self) -> bool { true }")
needle='println!("verified arena overflow and declaration-cache collision tests passed");'
addition='''
    assert!(verified_policy::eval_closed_hit(42,8,42,8));
    assert!(!verified_policy::eval_closed_hit(42,8,42,9));
    assert!(!verified_policy::eval_closed_hit(u32::MAX,0,u32::MAX,0));
    assert!(verified_policy::eval_open_hit(42,7,8,42,7,8));
    assert!(!verified_policy::eval_open_hit(42,7,8,42,9,8));
    assert!(!verified_policy::eval_open_hit(42,7,8,42,7,9));
    assert!(!verified_policy::inst_hit(42,7,42,8));
    assert!(!verified_policy::inst_hit(u32::MAX,0,u32::MAX,0));
    assert_eq!(verified_policy::deq_pair(17,8),verified_policy::deq_pair(8,17));
    println!("verified actual eval/inst exact cache key and sentinel regressions passed");'''
assert s.count(needle)==1;s=s.replace(needle,needle+addition)
Path("engines/slean-kernel/examples/m18_exact_cache.rs").write_text(s,"utf-8")
# Concrete source Dirty.reset boundary regression, both sparse and full clearing.
p=Path("engines/slean-kernel/src/nbe/mod.rs");s=p.read_text("utf-8-sig")
anchor="/// The entries an array a check only adds to may hold"
test="""#[cfg(test)]
#[test]
fn research_dirty_reset_no_stale_value_ids() {
    for writes in [&[1usize,1,3][..], &[1usize,1,3,7,9][..]] {
        let mut table=[u32::MAX;16];
        let mut d=Dirty::default();
        for &slot in writes {
            table[slot]=slot as u32;
            d.mark(slot,table.len());
        }
        d.clear(&mut table,|x|*x=u32::MAX);
        assert!(table.iter().all(|x|*x==u32::MAX));
        assert!(d.slots.is_empty() && !d.full);
    }
}

"""
assert s.count(anchor)==1;s=s.replace(anchor,test+anchor)
p.write_text(s,"utf-8")

