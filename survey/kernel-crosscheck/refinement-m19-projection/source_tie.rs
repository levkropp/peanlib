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
let p=Path::new(&repo);
let ev=fs::read_to_string(p.join("engines/slean-kernel/src/nbe/eval.rs")).unwrap();
let inf=fs::read_to_string(p.join("engines/slean-kernel/src/nbe/infer.rs")).unwrap();
let wh=fs::read_to_string(p.join("engines/slean-kernel/src/nbe/whnf.rs")).unwrap();
let f=function(&ev,"pub(super) fn proj_field(");
ordered(&f,&["let Some((c, _, k)) = self.const_head(x)", "let Some(ConstantInfo::Ctor(cv)) = self.decl(c)", "cv.induct == s", "(cv.num_params as usize) + (i as usize) < k as usize", ".args(x)", ".get(cv.num_params as usize + i as usize)", ".copied()", "None"]);
let t=function(&inf,"pub(super) fn proj_type(");
ordered(&t,&["let (s, idx, x) = (NameId(n.a), n.b, V::of_field(n.c))", "let ty = self.whnf(xt)?", "self.const_head(ty)", "if i_name != s", "let ConstantInfo::Induct(i_val) = self.get(i_name)?", "i_val.ctors.len() != 1", "nargs as usize != i_val.num_params as usize + i_val.num_indices as usize", "let ctor = i_val.ctors[0]", "let mut r = self.const_type(ctor, i_levels)?", "for &a in args.iter().take(nparams)", "r = self.whnf(r)?", "Tag::Pi | Tag::PiTyped", "r = self.inst(r, a)?", "let is_prop_type = self.is_prop(ty)?", "for k in 0..idx", "r = self.whnf(r)?", "Tag::Pi | Tag::PiTyped", "if self.uses_arg(r)", "if is_prop_type && !self.is_prop(d)?", "let p = self.mk_proj(i_name, k, x)", "r = self.inst(r, p)?", "r = self.inst(r, self.w.unread)?", "r = self.whnf(r)?", "Tag::Pi | Tag::PiTyped", "if is_prop_type && !self.is_prop(d)?", "Ok(d)"]);
let r=function(&wh,"pub(super) fn reduce_proj_core(");
ordered(&r,&["if self.tag(x) == Tag::Str","let c = self.str_to_ctor(x)?","x = self.whnf(c)?","if let Some((c, _, _)) = self.const_head(x)","self.get(c)?","Ok(self.proj_field(s, i, x))"]);
for (n,v) in [("proj_field",&f),("proj_type",&t),("reduce_proj_core",&r)] {
    println!("{n} fnv1a={:016x}",fnv(v));
    fs::write(format!("{n}.pinned.rs.txt"),v).unwrap();
}
fs::write("SourceProjection.lean",r#"
namespace ProjectionExtract
def fieldIndex (params i : Nat) : Nat := params+i
def fieldGuard (same : Bool) (params i args : Nat) : Bool := same && decide (fieldIndex params i < args)
def inductGuard (same : Bool) (ctors args params indices : Nat) : Bool :=
  same && decide (ctors=1) && decide (args=params+indices)
def priorGuard (uses isPropType fieldProp : Bool) : Bool :=
  !uses || !isPropType || fieldProp
def finalGuard (isPropType fieldProp : Bool) : Bool := !isPropType || fieldProp
end ProjectionExtract
"#).unwrap();
}