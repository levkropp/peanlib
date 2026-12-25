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
let conv=fs::read_to_string(Path::new(&repo).join("engines/slean-kernel/src/nbe/conv.rs")).unwrap();
let proof=function(&conv,"pub(super) fn proof_irrel(");
ordered(&proof,&["if !self.query && self.statically_not_proof(t)","return Ok(None)","self.type_of(t)","if !self.is_prop(tt)?","return Ok(None)","let st = self.type_of(s)?","Ok(Some(self.def_eq(tt, st)?))"]);
let args=function(&conv,"fn def_eq_args(");
ordered(&args,&["let (ta, sa) = (self.args(t), self.args(s))","ta.iter().rev().zip(sa.iter().rev())","if !self.def_eq(a, b)?","return Ok(false)","Ok(ta.len() == sa.len())"]);
let app=function(&conv,"fn def_eq_app(");
ordered(&app,&["nt.tag != Tag::App || ns.tag != Tag::App","return Ok(false)","!self.def_eq(V::of_field(nt.a), V::of_field(ns.a))? || nt.c != ns.c","return Ok(false)","ta.iter().zip(&sa)","if !self.def_eq(a, b)?","return Ok(false)","Ok(true)"]);
let eta=function(&conv,"fn eta(&mut self");
ordered(&eta,&["self.tag(t) != Tag::Lam || self.tag(s) == Tag::Lam","return Ok(false)","let st = self.type_of(s)?","let s_type = self.whnf(st)?","Tag::Pi | Tag::PiTyped","let d = V::of_field(binder.d)","let x = self.open_local(d, V::NONE)","self.close(x)","self.mk_apps(s, &[x])","self.intern(Node::new(Tag::Expansion, open, binder.a, x.0, body.0, d.0))","self.def_eq(t, expanded)"]);
let zero=function(&conv,"fn is_nat_zero(");
ordered(&zero,&["v == self.w.nat_zero || self.nat_small(v) == Some(0)"]);
let pred=function(&conv,"fn nat_pred(");
ordered(&pred,&["Tag::Nat =>","u64::from(n.a) | (u64::from(n.b) << 32)","(x > 0).then(|| self.mk_nat_small(x - 1))","Tag::NatBig =>","self.big(n.a) - Natural::ONE","Some(self.mk_nat(x))","Tag::App if n.c == 1 && V::of_field(n.a) == self.w.nat_succ","Some(self.arg(v, 0))","_ => None"]);
let offset=function(&conv,"fn def_eq_offset(");
ordered(&offset,&["self.is_nat_zero(t) && self.is_nat_zero(s)","self.builtins().nat.then_some(true)","!(self.is_nat_offset(t) && self.is_nat_offset(s)) || !self.builtins().nat","return Ok(None)","(self.nat_pred(t), self.nat_pred(s))","return Ok(None)","Ok(Some(self.def_eq_core(a, b)?))"]);
let test=function(&conv,"fn is_nat_offset(");
ordered(&test,&["Tag::Nat => n.a != 0 || n.b != 0","Tag::NatBig => true","Tag::App => n.c == 1 && V::of_field(n.a) == self.w.nat_succ","_ => false"]);
for (n,v) in [("proof_irrel",&proof),("def_eq_args",&args),("def_eq_app",&app),("eta",&eta),("is_nat_zero",&zero),("nat_pred",&pred),("def_eq_offset",&offset),("is_nat_offset",&test)] {
    println!("{n} fnv1a={:016x}",fnv(v));
    fs::write(format!("{n}.pinned.rs.txt"),v).unwrap();
}
}