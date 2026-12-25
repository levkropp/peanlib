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
fn main() {
    let repo=env::args().nth(1).expect("pinned slean checkout");
    let p=Path::new(&repo);
    let w=fs::read_to_string(p.join("engines/slean-kernel/src/nbe/whnf.rs")).unwrap();
    let m=fs::read_to_string(p.join("engines/slean-kernel/src/nbe/mod.rs")).unwrap();
    let d=fs::read_to_string(p.join("engines/slean-term/src/decl.rs")).unwrap();
    let ev=fs::read_to_string(p.join("engines/slean-kernel/src/nbe/eval.rs")).unwrap();
    let arena=fs::read_to_string(p.join("engines/slean-kernel/src/nbe/arena.rs")).unwrap();
    let first=function(&d,"pub fn first_index_idx(");
    let major=function(&d,"pub fn major_idx(");
    ordered(&first,&["self.num_params as usize + self.num_motives as usize + self.num_minors as usize"]);
    ordered(&major,&["self.first_index_idx() + self.num_indices as usize"]);
    let h=function(&m,"fn head(&self, v: V)");
    let ch=function(&m,"fn const_head(&self, v: V)");
    let ar=function(&m,"fn args(&self, v: V)");
    let long=function(&m,"fn long_args(&self");
    let own=function(&m,"const fn own_args(");
    ordered(&m,&["const SPINE_PART: u32 = 32;"]);
    ordered(&own,&["(n - 1) % SPINE_PART + 1"]);
    ordered(&h,&["if n.tag == Tag::App","(V::of_field(n.a), n.c)","(v, 0)"]);
    ordered(&ch,&["let (h, k) = self.head(v);","(n.tag == Tag::Const).then_some((NameId(n.a), LevelsId(n.b), k))"]);
    ordered(&ar,&["if n.tag != Tag::App","smallvec::SmallVec::new()","else if n.c <= SPINE_PART","smallvec::SmallVec::from_slice(&self.spine[n.b as usize..(n.b + n.c) as usize])","self.long_args(n)"]);
    ordered(&long,&["let mut args = smallvec::SmallVec::from_elem(V::NONE, n.c as usize);","let (end, own) = (n.c as usize, own_args(n.c) as usize);","args[end - own..end].copy_from_slice(&self.spine[at..at + own]);","if end == own","return args;","n = self.node(self.spine[at - 1]);"]);
    let ma=function(&m,"fn mk_apps(");
    let short=function(&m,"fn mk_short_spine(");
    let spine=function(&m,"fn mk_spine(");
    let spine_new=function(&m,"fn mk_spine_new(");
    ordered(&ma,&["if args.is_empty()", "return f;", "let of = if n.tag == Tag::App { n.c as usize } else { 0 };",
       "if of + args.len() > SPINE_PART as usize","return self.mk_long_spine(f, args);","self.mk_short_spine(f, &n, args)"]);
    ordered(&short,&["if n.tag != Tag::App","return self.mk_spine(f, args);",
       "let (head, lo, m) = (V::of_field(n.a), n.b as usize, n.c as usize);",
       "c.tag == Tag::App && c.d == h32 && c.a == head.0 && c.c as usize == len",
       "s[..m] == spine[lo..lo + m] && s[m..] == *args",
       "self.spine.extend_from_within(lo..lo + m);","push_spine(&mut self.spine, args);"]);
    ordered(&spine,&["n.tag == Tag::App","n.d == h32","n.a == head.0","n.c as usize == args.len()",
       "spine[n.b as usize..(n.b + n.c) as usize] == *args",
       "Ok(id) => V::of_field(id)","Err(slot) => self.mk_spine_new(head, args, h32, slot)"]);
    ordered(&spine_new,&["self.number_of(self.spine.len() + args.len());","let start = self.spine.len() as u32;",
       "push_spine(&mut self.spine, args);","Node::new(Tag::App, open, head.0, start, args.len() as u32, h32)"]);
    let ri=function(&w,"pub(super) fn rule_index(");
    ordered(&ri,&["r.rules.iter().position(|x| x.ctor == ctor)","self.rec_rules.get(&(r.cval.name, ctor))","r.rules.iter().position(|x| x.ctor == ctor)","self.rec_rules","insert((r.cval.name, ctor), i.map(|i| i as u32))"]);
    let rec=function(&w,"fn reduce_ind_rec(");
    ordered(&rec,&[
      "let major_idx = r.major_idx();","if major_idx >= nargs as usize","return Ok(None);",
      "let args = self.args(v);","let mut major = args[major_idx];","if r.k","major = self.ctor_when_k(r, major)?;",
      "let mw = self.major_for_its_rule(major);","major = mw?;",
      "major = self.ctor_when_structure(r, induct, major)?;",
      "let mut lit: Option<Option<V>> = None;","if !self.builtins().nat","return Ok(None);",
      "lit = Some(self.nat_lit_pred(major))",
      "Some(None) => (self.names.nat_zero, 0)","Some(Some(_)) => (self.names.nat_succ, 1)",
      "let Some((ctor, _, k)) = self.const_head(major)","(ctor, k)",
      "let Some(ri) = self.rule_index(r, ctor)","let rule = &r.rules[ri];",
      "if rule.nfields > k || self.st.levels(ls).len() != r.cval.level_params.len()",
      "return Ok(None);","self.rules.get(&(r.cval.name, ri as u32, ls))",
      "let sub = self.mk_sub(r.cval.name, &r.cval.level_params, ls)?;",
      "let f = self.eval(rule.rhs, EnvId::EMPTY, sub)?;",
      "self.rules.insert((r.cval.name, ri as u32, ls), f);",
      "let mut all: smallvec::SmallVec<[V; 16]> = smallvec::SmallVec::new();",
      "all.extend_from_slice(&args[..r.first_index_idx()]);",
      "Some(Some(p)) if rule.nfields == 1 => all.push(p)","Some(_) => {}",
      "let margs = self.args(major);","all.extend_from_slice(&margs[margs.len() - rule.nfields as usize..]);",
      "all.extend_from_slice(&args[major_idx + 1..]);","Ok(Some(self.mk_apps(rhs, &all)))"]);
    ordered(&arena,&["pub const EMPTY: EnvId = EnvId(0, SEALED);"]);
    ordered(&m,&["pub(super) const ENV_RUN: usize = 6;","const FRAME_PART: usize = 256;",
       "self.envs.push(EnvNode {","head: V::NONE","tail: EnvId::EMPTY","len: 0",
       "base: EnvId::EMPTY","run: [V::NONE; ENV_RUN - 1]","depth: 0","open: false","frame: false","sparse: false"]);
    let en=function(&ev,"pub(super) fn eval_node(");
    let em=function(&ev,"fn eval_miss(");
    let wide=function(&ev,"fn eval_app_wide(");
    let sl=function(&ev,"fn eval_slow(");
    let ce=function(&m,"pub(super) fn closure_env(");
    let trim=function(&m,"pub(super) fn trim_node(");
    let push_all=function(&m,"pub(super) fn push_all(");
    let frame=function(&m,"fn frame_over_run(");
    let beta=function(&w,"fn beta(");
    ordered(&en,&["let env = if n.is_closed() { EnvId::EMPTY } else { env };",
       "if env == EnvId::EMPTY","let c = self.eval_closed[slot];",
       "if c.0 == e.0 && c.1 == sub.0","return Ok(V::of_field(c.2));",
       "self.eval_slow(e, n, env, sub, slot)"]);
    ordered(&sl,&["if env == EnvId::EMPTY","self.eval_memo.get(&(e.0, env.0, sub.0))",
       "let v = self.eval_miss(e, n, env, sub)?;",
       "self.eval_memo.insert((e.0, env.0, sub.0), v)"]);
    ordered(&em,&["Shape::BVar(i) => self.read(env, i)?",
       "Shape::Sort(l) =>","let l = self.subst_level(sub, l);","self.mk_sort(l)",
       "Shape::Const(c, ls) =>","self.ensure_const(c)?;","let ls = self.subst_levels(sub, ls);","self.mk_const(c, ls)",
       "Shape::App(..) =>","args[0] = n.app_arg();","let mut f = n.app_fn();",
       "args[k] = fnode.app_arg();","f = fnode.app_fn();","let fv = self.eval(f, env, sub)?;",
       "vs[i] = self.eval(args[k - 1 - i], env, sub)?;","self.mk_apps(fv, &vs[..k])",
       "Shape::Lam(..) =>","let (env, open) = self.closure_env(env, e, n)?;",
       "self.intern(Node::new(Tag::Lam, open, e.0, env.0, sub.0, 0))",
       "Shape::Pi(t, _) =>","let d = self.eval(t, env, sub)?;",
       "let (env, open) = self.closure_env(env, e, n)?;",
       "self.intern(Node::new(Tag::Pi, open, e.0, env.0, sub.0, d.0))",
       "Shape::NatSmall(v) => self.mk_nat_small(v)","Shape::NatBig(id) =>",
       "let v = self.st.nat(id).clone();","self.mk_nat(v)"]);
    ordered(&wide,&["args.push(fnode.app_arg());","f = fnode.app_fn();","let fv = self.eval(f, env, sub)?;",
       "for &a in args.iter().rev()","vs.push(self.eval(a, env, sub)?);","Ok(self.mk_apps(fv, &vs))"]);
    ordered(&ce,&["let kept = self.trim_node(env, e, n)?;",
       "let open = self.envs[kept.0 as usize].open;","if open && kept == env && n.loose_bvar_range() > 63",
       "Ok((kept, open))"]);
    ordered(&trim,&["if n.is_closed()","return Ok(EnvId::EMPTY);"]);
    ordered(&push_all,&["let run = ENV_RUN + 1;","let first = run - depth;",
       "let framed = if vals.len() < first","0","first + run * ((vals.len() - first) / run)",
       "if framed > 0","self.frame_over_run(env, &vals[..framed])?",
       "for &v in &vals[framed..]","e = self.push(e, v)?;","Ok(e)"]);
    ordered(&frame,&["self.frame_vals.extend(vals.iter().rev().copied());",
       "if !t.frame && t.len > 0","self.frame_vals.push(t.head)",
       "self.frame_vals.extend(run.iter().copied());","self.frame_at_hashed(start, h32, b.tail)"]);
    ordered(&beta,&["let (sub, env) = (Sub(n.c), EnvId::of_field(n.b));",
       "let mut body = ExprId(n.a);","let mut i = 0;",
       "while i < args.len()","let Shape::Lam(_, b) = self.ex(body).shape()",
       "i += 1;","body = b;","let env = self.push_all(env, &args[..i])?;",
       "let r = self.eval(body, env, sub)?;","Ok(self.mk_apps(r, &args[i..]))"]);
    for (n,s) in [("first_index_idx",first),("major_idx",major),("head",h),("const_head",ch),("args",ar),("long_args",long),("own_args",own),("mk_apps",ma),("mk_short_spine",short),("mk_spine",spine),("mk_spine_new",spine_new),("rule_index",ri),("reduce_ind_rec",rec),("eval_node",en),("eval_miss",em),("eval_app_wide",wide),("eval_slow",sl),("closure_env",ce),("trim_node",trim),("push_all",push_all),("frame_over_run",frame),("beta",beta)] {
        println!("{n} body_bytes={} fnv={:016x}",s.len(),fnv(&s));
        fs::write(format!("source_{n}.rs.txt"),&s).unwrap();
    }
    // The output translation is deliberately only recognized operations,
    // not an unrestricted Rust semantic interpreter. Helpers/arena/usize
    // validity and executable compiler correspondence remain explicit.
    fs::write("SourceExtract.lean",r#"-- Generated by source_tie.rs after exact pinned Rust operation checks.
namespace SleanSourceExtract
def spinePart : Nat := 32
def ownArgs (n : Nat) : Nat := (n-1) % spinePart + 1
def firstIndex (p m k : Nat) : Nat := p+m+k
def majorIndex (p m k i : Nat) : Nat := firstIndex p m k+i
def suffixFields (args : List α) (n : Nat) : List α := args.drop (args.length-n)
def assemble (args : List α) (first major : Nat) (fields : List α) : List α :=
  args.take first ++ fields ++ args.drop (major+1)
def readSlice (arena : List α) (start length : Nat) : List α := (arena.drop start).take length
def publishShort (arena args : List α) : List α × Nat × Nat := (arena ++ args,arena.length,args.length)
def emptyEnv : Nat := 0
def envRun : Nat := 6
def framePart : Nat := 256
def frameCount (n depth : Nat) : Nat :=
  let run := envRun+1
  let first := run-depth
  if n < first then 0 else first + run*((n-first)/run)
end SleanSourceExtract
"#).unwrap();
    println!("exact source fragments matched; generated SourceExtract.lean");
}