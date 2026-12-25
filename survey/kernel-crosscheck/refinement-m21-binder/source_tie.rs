use std::{env,fs,path::Path};

fn function(src: &str, marker: &str) -> String {
    let start=src.find(marker).unwrap_or_else(||panic!("missing {marker}"));
    let brace=start+src[start..].find('{').expect("body");
    let mut depth=0usize;
    for (off,ch) in src[brace..].char_indices() {
        match ch { '{'=>depth+=1,'}'=>{depth-=1;if depth==0{return src[start..brace+off+1].to_string()}},_=>{} }
    }
    panic!("unterminated {marker}")
}
fn compact(s:&str)->String{s.chars().filter(|c|!c.is_whitespace()).collect()}
fn ordered(src:&str, pieces:&[&str]) {
    let s=compact(src);let mut at=0;
    for part in pieces {
        let q=compact(part);
        let off=s[at..].find(&q).unwrap_or_else(||panic!("missing ordered source fragment: {part}"));
        at+=off+q.len();
    }
}
fn fnv(s:&str)->u64{s.as_bytes().iter().fold(0xcbf29ce484222325u64,|h,b|(h^u64::from(*b)).wrapping_mul(0x100000001b3))}
fn main(){
let repo=env::args().nth(1).expect("pinned checkout");
let p=Path::new(&repo).join("engines/slean-kernel/src");
let conv=fs::read_to_string(p.join("nbe/conv.rs")).unwrap();
let loc=fs::read_to_string(p.join("nbe/locals.rs")).unwrap();
let modu=fs::read_to_string(p.join("nbe/mod.rs")).unwrap();
let bind=fs::read_to_string(p.join("nbe/bind.rs")).unwrap();
let lev=fs::read_to_string(p.join("level.rs")).unwrap();
let checks: Vec<(&str,&str,&str,Vec<&str>)>=vec![
("binding",&conv,"fn def_eq_binding(",vec!["let r = self.def_eq_binding_open(t, s, &mut opened)","for x in opened.into_iter().rev()","self.close(x)","r"]),
("binding_open",&conv,"fn def_eq_binding_open(",vec!["self.under(t), self.under(s)","self.under_dom(&mut t)?","self.under_dom(&mut s)?","if dt != ds && !self.def_eq(dt, ds)?","if self.under_reads(&t, opened)? || self.under_reads(&s, opened)?","self.open_local(ds, V::NONE)","opened.push(x)","self.w.unread","self.under_next(&mut t, x, kind)?","self.under_next(&mut s, x, kind)? && more","self.under_value(t)?","self.under_value(s)?","self.def_eq(t, s)"]),
("under",&conv,"fn under(&self",vec!["Tag::PiTyped | Tag::Expansion","Under::Type(v, Box::default())","Under::Term(ExprId(n.a), EnvId::of_field(n.b), Sub(n.c))"]),
("under_dom",&conv,"fn under_dom(",vec!["Under::Term(e, env, sub)","self.ex(*e).binder_type()","self.eval(d, *env, *sub)","Under::Type(p, b)","self.replace(d, b)"]),
("under_reads",&conv,"fn under_reads(",vec!["self.reads_binder_quickly(b, &n)","Reads::Maybe if self.holes_off","reads != Reads::No","Under::Type(p, _) => !V::of_field(self.node(*p).b).is_none()","self.loose_vars().collect()","names.extend_from_slice(opened)","if own || names.is_empty()","if !self.holes_off","self.w.unread","self.under_next(&mut under, x, ExprKind::Lam)?","self.names_any(v, &names)"]),
("under_next",&conv,"fn under_next(",vec!["Under::Term(e, env, _)","*env = self.push(*env, x)?","*e = self.ex(*e).binder_body()","Under::Type(p, b)","b.bind(V::of_field(n.b), x)","*p = V::of_field(n.c)","Tag::PiTyped => Ok(true)","Tag::Pi =>","self.replace(*p, b)?","*u = self.under(v)"]),
("under_value",&conv,"fn under_value(",vec!["Under::Term(e, env, sub) => self.eval(e, env, sub)","Under::Type(p, mut b) => self.replace(p, &mut b)"]),
("local_add",&loc,"pub(super) fn add(",vec!["number_below(self.all.len(), most)","self.all.push(LocalDecl","ty","val","New(i)"]),
("local_open",&loc,"pub(super) fn open(",vec!["self.open.push(x)"]),
("local_close",&loc,"pub(super) fn close(",vec!["let last = self.open.pop()","debug_assert_eq!(last, Some(x)"]),
("mk_fvar",&modu,"fn mk_fvar(",vec!["self.intern(Node::new(Tag::FVar, open, x.number(), 0, 0, 0))"]),
("open_variable",&modu,"fn open_variable(",vec!["self.most().min(u32::MAX - terms::LOCAL_FVAR_BASE)","self.lctx.add(ty, val, most)","self.mk_fvar(new, fvar)","self.lctx.open(fv)"]),
("bound_bind",&bind,"pub(super) fn bind(",vec!["if !x.is_none()","self.pairs.push((x, a))","self.first.0.min(x.0)","self.done.clear()"]),
("replace_under",&bind,"fn replace_under(",vec!["self.open_local(d.0, d.1)","self.close(y)","self.lctx.name(j, old.name, old.bi)","done: FxHashMap::default()","..b.clone()","inner.bind(x, y)","self.replace(v, &mut inner)?"]),
("replace",&bind,"pub(super) fn replace(",vec!["b.pairs.is_empty() || !self.open(v) || v.0 < b.first.0","if n.tag == Tag::FVar","b.pairs.iter().rev().find","a.map_or(v, |(_, a)| *a)","b.done.get(&v)","self.guard()?","Tag::App","Tag::Proj","Tag::MData","Tag::Lam | Tag::Pi | Tag::Let","Tag::PiTyped | Tag::Expansion","if x.is_none() || d == d0","self.replace_under(x, (d, V::NONE), V::of_field(n.c), b)?","b.done.insert(v, r)"]),
("quick_shapes",&conv,"fn quick_shapes(",vec!["Tag::Lam, Tag::Lam | Tag::Expansion","self.def_eq_binding(t, s)?","binder(a) && binder(b)","self.def_eq_binding(t, s)?","Tag::Sort, Tag::Sort","self.level_equiv(LevelId(nt.a), LevelId(ns.a))"]),
("level_eq",&modu,"fn level_equiv(",vec!["if a == b","return true","if a.0 <= b.0","self.level_eq.get(&key)","crate::level::LevelOps::level_equiv(&mut self.st, a, b)","self.level_eq.insert(key, r)"]),
("levels_eq",&modu,"fn levels_equiv(",vec!["if a == b","return true","self.st.levels(a)","self.st.levels(b)","la.len() == lb.len() && la.iter().zip(&lb).all(|(&x, &y)| self.level_equiv(x, y))"]),
("raw_level_eq",&lev,"fn level_equiv(",vec!["a == b ||","self.normalize(a)","self.normalize(b)","na == nb"])
];
for (name,src,marker,pieces) in checks {
 let f=function(src,marker);ordered(&f,&pieces);
 println!("{name} fnv1a={:016x}",fnv(&f));
 fs::write(format!("{name}.pinned.rs.txt"),f).unwrap();
}
}