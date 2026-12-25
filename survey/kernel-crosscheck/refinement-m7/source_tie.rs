use std::{env,fs,path::Path,process::Command};
fn compact(s:&str)->String{s.lines().map(|l|l.split("//").next().unwrap()).flat_map(|l|l.chars().filter(|c|!c.is_whitespace())).collect()}
fn body<'a>(text:&'a str,sig:&str)->&'a str {
 let i=text.find(sig).unwrap(); let a=text[i..].find('{').unwrap()+i; let mut depth=1;
 for (j,c) in text[a+1..].char_indices(){if c=='{'{depth+=1}if c=='}'{depth-=1}if depth==0{return &text[a+1..a+1+j]}}
 panic!("unclosed")
}
fn main(){
 let a:Vec<_>=env::args().collect();assert_eq!(a.len(),3);let root=Path::new(&a[1]);
 for(p,h)in[
 ("engines/slean-kernel/src/nbe/mod.rs","ac28440ba87b5005418814377ea9471ea2ffb122"),
 ("engines/slean-kernel/src/level.rs","f35e5ceb66c9af8a1af7100d816167ab13e49a68"),
 ("engines/slean-kernel/src/nbe/infer.rs","b19de12e195197a04e457359bbe3ade35555c5da"),
 ("engines/slean-kernel/src/nbe/eval.rs","f6a5681a3b4c43fd57a3ffa21fdb829a6e6264e5"),
 ]{
 let o=Command::new("git").current_dir(root).args(["hash-object",p]).output().unwrap();assert!(o.status.success());assert_eq!(String::from_utf8(o.stdout).unwrap().trim(),h);
 }
 let m=fs::read_to_string(root.join("engines/slean-kernel/src/nbe/mod.rs")).unwrap();
 assert_eq!(compact(body(&m,"fn subst_level(&mut self, sub: Sub, l: LevelId)")),compact(r#"
        if sub == Sub::ID || !self.st.level(l).has_param() { return l; }
        if let LevelView::Param(p) = self.st.level_view(l) {
            let (ps, vs) = &self.sub_args[sub.0 as usize];
            debug_assert_eq!(ps.len(), vs.len());
            return ps.iter().position(|&q| q == p).and_then(|i| vs.get(i).copied()).unwrap_or(l);
        }
        if let Some(&r) = self.sub_level.get(&(sub.0, l)) { return r; }
        let (ps, vs) = self.sub_args[sub.0 as usize].clone();
        let r = crate::level::LevelOps::instantiate_level(&mut self.st, l, &ps, &vs, false);
        self.sub_level.insert((sub.0, l), r);
        r
 "#));
 let mk=compact(body(&m,"fn mk_sub(&mut self, c: NameId, params: &[NameId], values: LevelsId)"));
 assert!(mk.starts_with("letnls=self.st.levels(values).len();ifparams.len()!=nls{"));
 assert!(mk.contains("ifparams.is_empty(){returnOk(Sub::ID);}"));
 let level=fs::read_to_string(root.join("engines/slean-kernel/src/level.rs")).unwrap();
 assert_eq!(compact(body(&level,"fn instantiate_level(")),compact(r#"
        let n = *self.level(l);
        if !n.has_param() { return l; }
        match n.view() {
            LevelView::Param(p) => match ps.iter().position(|&q| q == p) {
                Some(i) if i < ls.len() => ls[i],
                _ => l,
            },
            LevelView::Succ(a) => {
                let a2 = self.instantiate_level(a, ps, ls, meta);
                if a2 == a { l } else { self.mk_succ(a2) }
            }
            LevelView::Max(a, b) => {
                let (a2, b2) = (self.instantiate_level(a, ps, ls, meta), self.instantiate_level(b, ps, ls, meta),);
                if meta {
                    self.mk_level_max_prime(a2, b2)
                } else if a2 == a && b2 == b && !self.names_one_of(l, ps) {
                    l
                } else {
                    self.mk_max_simp(a2, b2)
                }
            }
            LevelView::IMax(a, b) => {
                let (a2, b2) = (self.instantiate_level(a, ps, ls, meta), self.instantiate_level(b, ps, ls, meta),);
                if meta {
                    self.mk_level_imax_prime(a2, b2)
                } else if a2 == a && b2 == b && !self.names_one_of(l, ps) {
                    l
                } else {
                    self.mk_imax_simp(a2, b2)
                }
            }
            LevelView::Zero | LevelView::MVar(_) => l,
        }
 "#));
 fs::write(&a[2],r#"import KernelLevels.Right
namespace RestrictedDependent
open KernelLevels
-- Actual subst_level on represented universe trees. Cache/writeback state is
-- represented by a lookup function; index validity, flags and cache invariant remain.
def sourceSub (isId : Bool) (ps : List Nat) (ls : List Level)
    (cache : Level → Option Level) (l : Level) : Level :=
  if isId || !hasParam l then l else
  match l with
  | .param p => ((ps.findIdx? (· == p)).bind fun i => ls[i]?).getD l
  | _ => (cache l).getD (instantiateLevel ps ls false l)
end RestrictedDependent
"#).unwrap();
 println!("Recognized exact actual instantiate_level, subst_level and mk_sub arity gate.");
}