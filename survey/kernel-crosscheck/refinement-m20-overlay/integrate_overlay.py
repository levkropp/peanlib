from pathlib import Path
# Eliminate all native unchecked reads in isolated kernel crate.
p=Path("engines/slean-kernel/src/nbe/arena.rs");s=p.read_text("utf-8-sig")
for old,new in [
 ("unsafe { *self.0.get_unchecked(v.0 as usize) }","self.0[v.0 as usize]"),
 ("unsafe { self.0.get_unchecked(v.0 as usize) }","&self.0[v.0 as usize]"),
 ("unsafe { self.0.get_unchecked_mut(v.0 as usize) }","&mut self.0[v.0 as usize]"),
 ("unsafe { self.0.get_unchecked(e.0 as usize) }","&self.0[e.0 as usize]"),
 ("unsafe { *self.0.get_unchecked(at) }","self.0[at]"),
]:
 assert s.count(old)==1;s=s.replace(old,new)
s=s.replace("/// Value `v`'s node.","/// Value `v`'s node (M20 checked read).")
p.write_text(s,"utf8")
p=Path("engines/slean-kernel/src/lib.rs");s=p.read_text("utf-8-sig")
anchor="#![deny(unsafe_op_in_unsafe_fn)]";assert s.count(anchor)==1
s=s.replace(anchor,anchor+"\n#![forbid(unsafe_code)] // M20 research: checked arena reads only")
p.write_text(s,"utf8")
# All actual overlay intern returns checked by exact structured readback.
p=Path("engines/slean-term/src/local.rs");s=p.read_text("utf-8-sig")
anchor="fn idx_fold(h: u64) -> u32 {";assert s.count(anchor)==1
# place statics before existing inline attribute so both remain valid
idx=s.index("#[inline(always)]\n"+anchor)
s=s[:idx]+"""// M20 research-only exact identity counters: (base,local) for each kind.
static RESEARCH_IDENTITY: [std::sync::atomic::AtomicUsize;16] =
    [const { std::sync::atomic::AtomicUsize::new(0) };16];
fn research_hit(kind:usize,id:u32) {
    let i=kind*2+usize::from(id & LOCAL_BIT != 0);
    RESEARCH_IDENTITY[i].fetch_add(1,std::sync::atomic::Ordering::Relaxed);
}
"""+s[idx:]
anchor="    pub fn base(&self) -> &'a Frozen {"
idx=s.index(anchor);s=s[:idx]+"""    /// M20 research counters, for base/local returns by intern kind.
    pub fn research_identity_counts() -> [usize;16] {
        std::array::from_fn(|i|RESEARCH_IDENTITY[i].load(std::sync::atomic::Ordering::Relaxed))
    }

"""+s[idx:]
def wrap(name,pre,post):
 global s
 start=s.index("    fn "+name+"(")
 i=s.index("{",start);j=i+1;depth=1
 while depth:
  depth+=int(s[j]=="{")-int(s[j]=="}");j+=1
 orig=s[i+1:j-1]
 s=s[:i+1]+"\n"+pre+"\n        let checked_id=(|| {"+orig+"})();\n"+post+"\n        checked_id\n    "+s[j-1:]
wrap("intern_str","","        assert_eq!(self.str(checked_id),s,\"overlay string readback\");research_hit(0,checked_id.0);")
wrap("intern_name","","        assert_eq!(self.name_view(checked_id),v,\"overlay structured name readback\");research_hit(1,checked_id.0);")
wrap("intern_level","","        assert_eq!(self.level_view(checked_id),v,\"overlay level readback\");research_hit(2,checked_id.0);")
wrap("intern_levels","","        assert_eq!(self.levels(checked_id),ls,\"overlay level-list readback\");research_hit(3,checked_id.0);")
wrap("intern_expr","","        assert_eq!(self.expr_view(checked_id),v,\"overlay expression readback\");research_hit(4,checked_id.0);")
wrap("intern_big_nat","        let expected=n.clone();","        assert_eq!(self.nat(checked_id),&expected,\"overlay big-natural readback\");research_hit(5,checked_id.0);")
wrap("intern_mdata","        let expected=m.clone();","        assert_eq!(self.mdata(checked_id),&expected,\"overlay metadata readback\");research_hit(6,checked_id.0);")
wrap("intern_syntax","        let expected=s.clone();","        assert!(self.syntax(checked_id)==&expected,\"overlay syntax readback\");research_hit(7,checked_id.0);")
p.write_text(s,"utf8")
# Every actual kernel value and environment constructor checked for identity.
p=Path("engines/slean-kernel/src/nbe/mod.rs");s=p.read_text("utf-8-sig")
anchor="const MOST: u32 = u32::MAX - 2;"
assert s.count(anchor)==1
s=s.replace(anchor,anchor+"""
// M20 exact source readback counters, only in isolated research build.
static RESEARCH_READBACK: [std::sync::atomic::AtomicUsize;4] =
    [const {std::sync::atomic::AtomicUsize::new(0)};4];
/// M20: node, spine, push, push_all successful identity checks.
pub fn research_readback_counts() -> [usize;4] {
    std::array::from_fn(|i|RESEARCH_READBACK[i].load(std::sync::atomic::Ordering::Relaxed))
}
fn research_readback(k:usize) {
    RESEARCH_READBACK[k].fetch_add(1,std::sync::atomic::Ordering::Relaxed);
}
""")
def wrapfn(name,pre,post):
 global s
 start=s.index("fn "+name+"(")
 i=s.index("{",start);j=i+1;depth=1
 while depth:
  depth+=int(s[j]=="{")-int(s[j]=="}");j+=1
 orig=s[i+1:j-1]
 s=s[:i+1]+"\n"+pre+"\n        let checked=(|| {"+orig+"})();\n"+post+"\n        checked\n    "+s[j-1:]
wrapfn("intern","","        assert_eq!(self.node(checked),n,\"exact value intern readback\");research_readback(0);")
# specialized applications use intern_new; check physical descriptor on every publication.
anchor="        self.val_index.insert_at(slot, h32, v.0);\n        v"
assert s.count(anchor)==1
s=s.replace(anchor,"        self.val_index.insert_at(slot, h32, v.0);\n        assert_eq!(self.node(v),n,\"exact new value descriptor\");\n        assert_eq!(self.vals.len(),self.memo.len());\n        v")
wrapfn("mk_apps","""        let (expected_head,_) = self.head(f);
        let mut expected:Vec<V>=self.args(f).iter().copied().collect();
        expected.extend_from_slice(args);""",
"""        assert_eq!(self.head(checked).0,expected_head,"application head identity");
        assert_eq!(&self.args(checked)[..],&expected[..],"application argument identity");
        research_readback(1);""")
wrapfn("push","        let old_len=self.envs[env.0 as usize].len;",
"""        if let Ok(e)=checked {
            assert_eq!(self.envs[e.0 as usize].len,old_len+1);
            assert_eq!(self.env_get(e,0)?,v);
            for i in 0..old_len {assert_eq!(self.env_get(e,i+1)?,self.env_get(env,i)?,"environment push identity");}
            research_readback(2);
        }""")
wrapfn("push_all","        let old_len=self.envs[env.0 as usize].len;",
"""        if let Ok(e)=checked {
            assert_eq!(self.envs[e.0 as usize].len as usize,old_len as usize+vals.len());
            for (i,v) in vals.iter().rev().enumerate(){assert_eq!(self.env_get(e,i as u32)?,*v,"framed argument identity");}
            for i in 0..old_len {assert_eq!(self.env_get(e,i+vals.len() as u32)?,self.env_get(env,i)?,"framed tail identity");}
            research_readback(3);
        }""")
p.write_text(s,"utf8")
# Actual fixed proof wrapper reports all executed assertions.
p=Path("engines/slean-kernel/examples/m18_exact_cache.rs");s=p.read_text("utf-8-sig")
anchor='    println!("accepted and registered exact fixed direct theorem through actual restricted NBE loader; 156 entries");'
assert s.count(anchor)==1
s=s.replace(anchor,anchor+'\n    println!("overlay-readback-counts {:?} worker-readback-counts {:?}",Local::research_identity_counts(),slean_kernel::nbe::research_readback_counts());')
Path("engines/slean-kernel/examples/m20_exact_overlay.rs").write_text(s,"utf8")

