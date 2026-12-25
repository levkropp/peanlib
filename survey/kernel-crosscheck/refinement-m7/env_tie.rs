use std::{env,fs,path::Path,process::Command};
fn compact(s:&str)->String{s.lines().map(|l|l.split("//").next().unwrap()).flat_map(|l|l.chars().filter(|c|!c.is_whitespace())).collect()}
fn body<'a>(text:&'a str,sig:&str)->&'a str {
 let i=text.find(sig).unwrap();let a=text[i..].find('{').unwrap()+i;let mut depth=1;
 for(j,c)in text[a+1..].char_indices(){if c=='{'{depth+=1}if c=='}'{depth-=1}if depth==0{return &text[a+1..a+1+j]}}
 panic!("unclosed")
}
fn main(){
 let a:Vec<_>=env::args().collect();assert_eq!(a.len(),3);let root=Path::new(&a[1]);
 for(p,h)in[
 ("engines/slean-kernel/src/nbe/mod.rs","ac28440ba87b5005418814377ea9471ea2ffb122"),
 ("engines/slean-kernel/src/nbe/eval.rs","f6a5681a3b4c43fd57a3ffa21fdb829a6e6264e5"),
 ]{let o=Command::new("git").current_dir(root).args(["hash-object",p]).output().unwrap();assert!(o.status.success());assert_eq!(String::from_utf8(o.stdout).unwrap().trim(),h);}
 let m=fs::read_to_string(root.join("engines/slean-kernel/src/nbe/mod.rs")).unwrap();
 let e=fs::read_to_string(root.join("engines/slean-kernel/src/nbe/eval.rs")).unwrap();
 assert!(compact(&m).contains("pub(super)constENV_RUN:usize=6;"));
 let get=compact(body(&m,"fn env_get(&self, env: EnvId, i: u32)"));
 assert!(get.contains("if!n.frame{ifk<u32::from(n.depth){returnOk(ifk==0{n.head}else{n.run[(k-1)asusize]});}"));
 let push=compact(body(&m,"fn push_new(&mut self, env: EnvId, v: V, h32: u32, slot: usize)"));

 assert!(push.contains("run[0]=t.head;run[1..].copy_from_slice(&t.run[..ENV_RUN-2]);(t.base,t.depth+1,run)"));
 assert!(push.contains("head:v,tail:env,len:self.number(t.lenasusize+1)?,base,run,depth,"));
 assert_eq!(compact(body(&e,"fn read(&self, env: EnvId, i: u32)")),compact(r#"
        let v = self.env_get(env, i)?;
        if v == self.w.unread { return Self::no_term(); }
        Ok(v)
 "#));
 let inst=compact(body(&e,"fn inst_miss(&mut self, clo: V, x: V, slot: usize)"));
 assert!(inst.contains("letmutb=super::bind::Bound::default();b.bind(V::of_field(n.b),x);self.replace(V::of_field(n.c),&mutb)?"));
 assert!(inst.contains("letenv=self.push(EnvId::of_field(n.b),x)?;letbody=self.ex(ExprId(n.a)).binder_body();self.eval(body,env,Sub(n.c))?"));
 fs::write(&a[2],r#"import Lean4Lean.Theory.VExpr
namespace RestrictedDependent
open Lean4Lean
-- Abstract actual nonframe fast run. Slots include used prefix only;
-- unused fixed-array cells omitted. Collapse/frame branch deliberately not modeled.
structure Run where
  head : VExpr
  slots : List VExpr
  depth : Nat
def runRead (r : Run) (i : Nat) : Option VExpr :=
  if i < r.depth then
    if i = 0 then some r.head else r.slots[i-1]?
  else none
def pushRun (r : Run) (x : VExpr) : Run :=
  ⟨x,r.head :: r.slots,r.depth+1⟩
def rawPushSlots (head : VExpr) (slots : List VExpr) := head :: slots.take 4
def repRun (r : Run) : List VExpr := r.head :: r.slots
def validRun (r : Run) : Prop := r.depth = r.slots.length + 1
-- Actual Pi closure inst_miss: push x then eval original body, under the
-- evaluator representation hypothesis; abstract environment = simultaneous substitution.
def closureInst (sigma : VExpr.Subst) (body x : VExpr) : VExpr :=
  body.subst (sigma.cons x)
end RestrictedDependent
"#).unwrap();
 println!("Exact sources pinned; recognized nonframe run push/read and ordinary Pi closure inst_miss path.");
}