use std::{env,fs,path::Path,process::Command};
fn compact(s:&str)->String{s.lines().map(|l|l.split("//").next().unwrap()).flat_map(|l|l.chars().filter(|c|!c.is_whitespace())).collect()}
fn body<'a>(text:&'a str,sig:&str)->&'a str{
    let i=text.find(sig).unwrap();let a=text[i..].find('{').unwrap()+i;let mut depth=1;
    for (j,c) in text[a+1..].char_indices(){if c=='{'{depth+=1}if c=='}'{depth-=1}if depth==0{return &text[a+1..a+1+j]}}
    panic!("unclosed source body")
}
fn main(){
 let a:Vec<_>=env::args().collect();assert_eq!(a.len(),3);let root=Path::new(&a[1]);
 for(p,h)in[
 ("engines/slean-kernel/src/kcheck/restricted_core_research.rs","4ee1293a0c85e71517c6008fe2567860c6567b5e"),
 ("engines/slean-term/src/form.rs","5068aed46d883da3d4a8f5c1b9bf83225e35573a"),
 ("engines/slean-term/src/store.rs","db42e6c885c6e9c50387efe40a4785c78773529d"),
 ("engines/slean-olean/src/ndjson/read.rs","d81b7538c2b876d7795d1be6f93dafd9a09362fe"),
 ]{
 let o=Command::new("git").current_dir(root).args(["hash-object",p]).output().unwrap();
 assert!(o.status.success());assert_eq!(String::from_utf8(o.stdout).unwrap().trim(),h,"pin {p}");
 }
 let r=fs::read_to_string(root.join("engines/slean-kernel/src/kcheck/restricted_core_research.rs")).unwrap();
 assert_eq!(compact(body(&r,"fn infer(ctx:")),compact(r#"
 match t {
        Term::Sort(u) => Some(Term::Sort(u.checked_add(1)?)),
        Term::FVar(x) => lookup(*x,ctx),
        Term::True => Some(Term::Sort(0)),
        Term::Pi(a,b) => {
            let Term::Sort(u) = infer(ctx,a)? else { return None; };
            let Term::Sort(v) = infer(ctx,b)? else { return None; };
            Some(Term::Sort(if v == 0 { 0 } else { u.max(v) }))
        }
        Term::Lam(x,a,body) => {
            if lookup(*x,ctx).is_some() { return None; }
            let Term::Sort(_) = infer(ctx,a)? else { return None; };
            let mut new = Vec::with_capacity(ctx.len()+1);
            new.push((*x,(**a).clone()));
            new.extend_from_slice(ctx);
            let b = infer(&new,body)?;
            if mentions(*x,&b) { return None; }
            Some(Term::Pi(a.clone(),Box::new(b)))
        }
        Term::App(f,a) => {
            let Term::Pi(d,b) = infer(ctx,f)? else { return None; };
            let at = infer(ctx,a)?;
            if at == *d { Some(*b) } else { None }
        }
    }
 "#));
 assert_eq!(compact(body(&r,"fn mentions(x:")),compact(r#"
        match t {
            Term::Sort(_) | Term::True => false,
            Term::FVar(y) => x == *y,
            Term::Pi(a,b) | Term::App(a,b) => mentions(x,a) || mentions(x,b),
            Term::Lam(y,a,b) => mentions(x,a) || (x != *y && mentions(x,b)),
        }
 "#));
 assert_eq!(compact(body(&r,"fn lookup(x:")),compact("ctx.iter().find(|(y,_)| *y == x).map(|(_,t)| t.clone())"));
 assert_eq!(compact(body(&r,"fn theorem_gate(expected:")),compact("infer(&[],expected) == Some(Term::Sort(0)) && infer(&[],value) == Some(expected.clone())"));
 assert_eq!(compact(body(&r,"fn decode(&self,")),compact(r#"
        if fuel == 0 || *budget == 0 || !self.allocated.contains(&e) {
            return None;
        }
        *budget -= 1;
        match self.store.expr_view(e) {
            ExprView::Sort(l) if l == LevelId::ZERO => Some(Term::Sort(0)),
            ExprView::Const(c, ls) if c == self.true_name && ls == LevelsId::EMPTY => Some(Term::True),
            ExprView::BVar(i) => Some(Term::FVar(depth.checked_sub(1)?.checked_sub(i)?)),
            ExprView::Pi(_, a, b, _) => {
                let a = self.decode(a, depth, fuel - 1, budget)?;
                let b = self.decode(b, depth.checked_add(1)?, fuel - 1, budget)?;
                if mentions(depth, &b) { return None; }
                Some(Term::Pi(Box::new(a), Box::new(b)))
            }
            ExprView::Lam(_, a, b, _) => {
                let a = self.decode(a, depth, fuel - 1, budget)?;
                let b = self.decode(b, depth.checked_add(1)?, fuel - 1, budget)?;
                Some(Term::Lam(depth, Box::new(a), Box::new(b)))
            }
            ExprView::App(f, a) => {
                let f = self.decode(f, depth, fuel - 1, budget)?;
                let a = self.decode(a, depth, fuel - 1, budget)?;
                Some(Term::App(Box::new(f), Box::new(a)))
            }
            _ => None,
        }
 "#));
 assert!(compact(body(&r,"pub fn check_bound_normal(candidate:")).contains("if!theorem_gate(&ty,&val){returnErr(\"restrictedtypingrejected\".into());}Ok(())"));
 fs::write(&a[2],r#"import VerifiedFragment
namespace RealRestricted
open CoreTyping
def u32Max : Nat := 4294967295
def inferRust (G : Context) : Expr → Option Expr
  | .sort u => if u < u32Max then some (.sort (u+1)) else none
  | .fvar x => lookup x G
  | .const c => if c == 0 then some (.sort 0) else none
  | .pi a b => do
    let .sort u ← inferRust G a | none
    let .sort v ← inferRust G b | none
    some (.sort (if v=0 then 0 else max u v))
  | .lam x a body => do
    if (lookup x G).isSome then none else
      let .sort _ ← inferRust G a | none
      let b ← inferRust ((x,a)::G) body
      if mentions x b then none else some (.pi a b)
  | .app f a => do
    let .pi d b ← inferRust G f | none
    let ta ← inferRust G a
    if ta == d then some b else none

def theoremGate (expected value : Expr) : Bool :=
  inferRust [] expected == some (.sort 0) && inferRust [] value == some expected
-- Actual decoder's restricted, allocated-row view; abstract row read still
-- needs concrete serialized decoder/store/identity refinement.
inductive Row where
  | sortZero | trueConst | bvar (i : Nat) | pi (a b : Nat)
  | lam (a b : Nat) | app (f a : Nat) | invalid
def decode (read : Nat → Option Row) : Nat → Nat → Nat → Nat → Option (Expr × Nat)
  | 0, _, _, _ | _, 0, _, _ => none
  | f+1, budget+1, depth, i => do
    let row ← read i
    match row with
    | .sortZero => some (.sort 0,budget)
    | .trueConst => some (.const 0,budget)
    | .bvar j => if j < depth then some (.fvar (depth-1-j),budget) else none
    | .pi a b =>
      let (a,remaining) ← decode read f budget depth a
      if depth < u32Max then
        let (b,remaining) ← decode read f remaining (depth+1) b
        if mentions depth b then none else some (.pi a b,remaining)
      else none
    | .lam a b =>
      let (a,remaining) ← decode read f budget depth a
      if depth < u32Max then
        let (b,remaining) ← decode read f remaining (depth+1) b
        some (.lam depth a b,remaining)
      else none
    | .app a b =>
      let (a,remaining) ← decode read f budget depth a
      let (b,remaining) ← decode read f remaining depth b
      some (.app a b,remaining)
    | .invalid => none

-- Final data-path after authenticated byte/signature/target gate.
def run (read : Nat → Option Row) (baseline expected proof : Nat) : Bool :=
  match decode read 128 100000 0 baseline with
  | some (.sort 0, remaining) =>
    match decode read 128 remaining 0 expected with
    | some (ty,remaining) =>
      match decode read 128 remaining 0 proof with
      | some (val,_) => theoremGate ty val
      | none => false
    | none => false
  | _ => false
end RealRestricted
"#).unwrap();
 println!("Exact restricted source pins; decoder/infer/mentions/lookup/gate bodies recognized.");
}