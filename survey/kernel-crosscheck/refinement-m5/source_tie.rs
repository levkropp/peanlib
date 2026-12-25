use std::{env,fs,path::Path,process::Command};
fn compact(s:&str)->String {
    s.lines().map(|l|l.split("//").next().unwrap()).flat_map(|l|l.chars().filter(|c|!c.is_whitespace())).collect()
}
fn body<'a>(text:&'a str, signature:&str)->&'a str {
    let i=text.find(signature).expect("signature");
    let a=text[i..].find('{').unwrap()+i;
    let mut depth=1;
    let mut end=a+1;
    for (j,c) in text[a+1..].char_indices() {
        if c=='{' {depth+=1}
        if c=='}' {depth-=1}
        if depth==0 {end=a+1+j;break}
    }
    assert_eq!(depth,0);&text[a+1..end]
}
fn main(){
    let a:Vec<_>=env::args().collect();assert_eq!(a.len(),3);
    let root=Path::new(&a[1]);
    for (p,h) in [
        ("engines/slean-kernel/src/nbe/check.rs","b8044a52b73ea6dbf55ebcac54bbe80115f235ee"),
        ("engines/slean-kernel/src/nbe/infer.rs","b19de12e195197a04e457359bbe3ade35555c5da"),
        ("engines/slean-kernel/src/nbe/eval.rs","f6a5681a3b4c43fd57a3ffa21fdb829a6e6264e5"),
        ("engines/slean-kernel/src/nbe/locals.rs","b5fcd55b8e94947249b53e4585b89fcad37cb158"),
        ("engines/slean-kernel/src/nbe/decl.rs","ba1fbad12ce1dc7bad5c46ab267a8d1a3381b06d"),
        ("engines/slean-kernel/src/nbe/mod.rs","ac28440ba87b5005418814377ea9471ea2ffb122"),
    ] {
        let o=Command::new("git").current_dir(root).args(["hash-object",p]).output().unwrap();
        assert!(o.status.success());
        assert_eq!(String::from_utf8(o.stdout).unwrap().trim(),h,"source pin {p}");
    }
    let check=fs::read_to_string(root.join("engines/slean-kernel/src/nbe/check.rs")).unwrap();
    let infer=fs::read_to_string(root.join("engines/slean-kernel/src/nbe/infer.rs")).unwrap();
    let arg=body(&check,"fn check_arg_v(&mut self, a: V, d: V)");
    assert_eq!(compact(arg),compact(r#"
      let at = self.check_v(a)?;
      if at == d { return Ok(true); }
      if !self.is_eager_reduce_v(a) { return self.def_eq(at, d); }
      let saved = std::mem::replace(&mut self.eager, true);
      let r = self.def_eq(at, d);
      self.eager = saved;
      r
    "#));
    let fast=body(&check,"fn check_app_v(&mut self, v: V)");
    assert_eq!(compact(fast),compact(r#"
        if self.shown() { return self.check_app_shown(v); }
        let (h, k) = self.head(v);
        let args = self.args(v);
        let len = k as usize;
        let mut ft = self.check_v(h)?;
        let mut i = 0;
        while i < len {
            let Some(p) = self.ensure_pi(ft)? else {
                let app = self.mk_apps(h, &args[..=i]);
                return self.fun_expected(app);
            };
            let pn = self.node(p);
            if pn.tag != Tag::Pi {
                let mut b = super::bind::Bound::default();
                let mut p = p;
                loop {
                    let pn = self.node(p);
                    let (a, d) = (args[i], self.replace(V::of_field(pn.d), &mut b)?);
                    if !self.check_arg_v(a, d)? {
                        let p = self.replace(p, &mut b)?;
                        return self.app_mismatch_v(h, &args, i, FnType::Value(p));
                    }
                    b.bind(V::of_field(pn.b), a);
                    i += 1;
                    let t = V::of_field(pn.c);
                    if i < len && self.tag(t) == Tag::PiTyped {
                        p = t;
                        continue;
                    }
                    ft = self.replace(t, &mut b)?;
                    break;
                }
                continue;
            }
            let (mut tenv, s) = (EnvId::of_field(pn.b), Sub(pn.c));
            let mut tn_id = ExprId(pn.a);
            let mut tn = self.ex(tn_id);
            let mut d = V::of_field(pn.d);
            loop {
                let a = args[i];
                if !self.check_arg_v(a, d)? {
                    let fty = FnType::Term(tn_id, tenv, s);
                    return self.app_mismatch_v(h, &args, i, fty);
                }
                let body = tn.binder_body();
                let bn = self.ex(body);
                let x = match self.reads_binder_quickly(body, &bn) {
                    Reads::No => self.w.unread,
                    Reads::Yes | Reads::Maybe => a,
                };
                tenv = self.push(tenv, x)?;
                i += 1;
                if i < len && bn.kind() == ExprKind::Pi {
                    tn = bn;
                    tn_id = body;
                    d = self.eval(bn.binder_type(), tenv, s)?;
                    continue;
                }
                ft = self.eval_node(body, &bn, tenv, s)?;
                break;
            }
        }
        Ok(ft)
    "#));
    let shown=body(&check,"fn check_app_shown(&mut self, v: V)");
    assert_eq!(compact(shown.split("while i < args.len() {").next().unwrap()),compact(r#"
        let (h, _) = self.head(v);
        let args = self.args(v);
        let marks = (self.scoped, self.mode_uses);
        let mut parts = vec![h];
        for &a in &args {
            let f = self.mk_app(parts[parts.len() - 1], a);
            parts.push(f);
        }
        let (mut i, mut ft) = (args.len(), None);
        while i > 1 && ft.is_none() {
            i -= 1;
            let k = self.key(parts[i])?;
            ft = self.checked_before(k);
        }
        let (mut i, mut ft) = match ft {
            Some(t) => (i, t),
            None => (0, self.check_v(h)?),
        };
    "#));
    let suffix=shown.split("while i < args.len() {").nth(1).unwrap();
    assert_eq!(compact(suffix),compact(r#"
      let Some(p) = self.ensure_pi(ft)? else { return self.fun_expected(parts[i + 1]); };
      let d = self.dom(p)?;
      if !self.check_arg_v(args[i], d)? { return self.app_mismatch_v(h, &args, i, FnType::Value(p)); }
      ft = self.inst(p, args[i])?;
      i += 1;
      if i < args.len() {
        let k = self.key(parts[i])?;
        self.keep_check(k, ft, marks);
      }
    }
    Ok(ft)
    "#));
    // Recognize the actual constructor dispatch and local index read.
    let dispatch=compact(body(&check,"fn check_node(&mut self, v: V)"));
    assert!(dispatch.contains("Tag::Sort=>{self.check_level(LevelId(n.a))?;letl1=self.st.mk_succ(LevelId(n.a));Ok(self.mk_sort(l1))}"));
    assert!(dispatch.contains("Tag::Const=>{let(c,ls)=(NameId(n.a),LevelsId(n.b));self.const_use(c,ls,false)?;self.const_type(c,ls)}"));
    assert!(dispatch.contains("Tag::FVar=>self.local_type(v)"));
    assert!(dispatch.contains("Tag::App=>self.check_app_v(v)"));
    assert_eq!(compact(body(&infer,"fn local_type(&self, v: V)")),compact(r#"
        let t = self.lctx[self.node(v).a as usize].ty;
        if t.is_none() {
            let kind = self.stranger(v).unwrap_or(Stranger::FreeVar);
            return reject(kind.refusal());
        }
        Ok(t)
    "#));
    let cv=compact(body(&infer,"fn const_type(&mut self, c: NameId, ls: LevelsId)"));
    assert_eq!(cv,compact(r#"
        if let Some(&t) = self.const_ty.get(&(c, ls)) { return Ok(t); }
        let d = self.get(c)?;
        let sub = self.mk_sub(c, &d.cval().level_params, ls)?;
        let t = self.eval(d.cval().ty, EnvId::EMPTY, sub)?;
        self.const_ty.insert((c, ls), t);
        Ok(t)
    "#));
    assert_eq!(compact(body(&infer,"fn ensure_pi(&mut self, t: V)")),compact(r#"
        if matches!(self.tag(t), Tag::Pi | Tag::PiTyped) { return Ok(Some(t)); }
        let w = self.whnf(t)?;
        Ok(matches!(self.tag(w), Tag::Pi | Tag::PiTyped).then_some(w))
    "#));
    let eval=fs::read_to_string(root.join("engines/slean-kernel/src/nbe/eval.rs")).unwrap();
    assert_eq!(compact(body(&eval,"fn dom(&mut self, clo: V)")),compact(r#"
        let n = self.node(clo);
        match n.tag {
            Tag::Pi | Tag::PiTyped => Ok(V::of_field(n.d)),
            _ => {
                let t = self.ex(ExprId(n.a)).binder_type();
                self.eval(t, EnvId::of_field(n.b), Sub(n.c))
            }
        }
    "#));
    // Limited translation into a fail-closed Option model; memory, helper contracts
    // and cache preservation are deliberately not proven by this recognizer.
    fs::write(&a[2],r#"import CoreTyping
namespace CoreTyping
def checkArg (api : API) (a d : V) : Option Bool := do
  let atype ← api.checkV a
  if atype == d then some true
  else if !api.eagerArg a then api.defEq api.eagerMode atype d
  else api.defEq true atype d

-- Suffix after check_app_shown selects either head or cached prefix.
-- 'keep' represents key/keep_check success on the intermediate prefix,
-- and has no effect on representation in this immutable abstraction.
def appSuffix (api : API) (keep : V → Option Unit) :
    V → List V → Option V
  | ft, [] => some ft
  | ft, a::rest => do
    let p ← api.ensurePi ft
    let d ← api.dom p
    if !(← checkArg api a d) then none else do
      let ft' ← api.inst p a
      if !rest.isEmpty then
        let _ ← keep ft'
        appSuffix api keep ft' rest
      else appSuffix api keep ft' rest

-- Part construction is exact left-associative mk_app. The proof binds represented terms.
def partsBuild (mkApp : V → V → V) : V → List V → List V
  | h, [] => [h]
  | h, a::rest => h :: partsBuild mkApp (mkApp h a) rest

-- Actual longest-prior-prefix scan: decrement from args.len, test indices > 0.
-- Option distinguishes a key/row error from a successful scan with no hit.
def findPrior (parts : List V) (key : V → Option V) (cached : V → Option V) :
    Nat → Option (Option (Nat × V))
  | 0 | 1 => some none
  | n+2 => do
    let p ← parts[n+1]?
    let k ← key p
    match cached k with
    | some t => some (some (n+1,t))
    | none => findPrior parts key cached (n+1)

def shownApp (api : API) (mkApp : V → V → V) (key : V → Option V)
    (cached : V → Option V) (keep : V → Option Unit)
    (h : V) (args : List V) : Option V := do
  let hit ← findPrior (partsBuild mkApp h args) key cached args.length
  match hit with
  | none =>
    let ft ← api.checkV h
    appSuffix api keep ft args
  | some (i,ft) =>
    appSuffix api keep ft (args.drop i)

-- Real ensure_pi returns an existing Pi/PiTyped handle, or WHNF and tests tag.
def ensurePiBranch (isPi : V → Bool) (whnf : V → Option V) (t : V) :
    Option V := do
  if isPi t then some t
  else
    let w ← whnf t
    if isPi w then some w else none

-- Actual dom: direct n.d for Pi/PiTyped, other term binder eval in fallback.
def domBranch (isPi : V → Bool) (fieldD : V → V) (evalOther : V → Option V)
    (p : V) : Option V :=
  if isPi p then some (fieldD p) else evalOther p

-- Normal check_app_v, specialized to a singleton application spine (len=1)
-- and shown()=false. Neither inner chain can take its continuation branch.
-- Helper names expose the actual state transitions instead of assuming inst.
structure FastAPI where
  api : API
  tagPi : V → Bool
  replaceDomainEmpty : V → Option V
  bindReplaceBody : V → V → Option V
  closureDomain : V → V
  readAndPushEvalBody : V → V → Option V

def fastSingle (f : FastAPI) (h a : V) : Option V := do
  let ft ← f.api.checkV h
  let p ← f.api.ensurePi ft
  if !f.tagPi p then do
    let d ← f.replaceDomainEmpty p
    if !(← checkArg f.api a d) then none else f.bindReplaceBody p a
  else
    if !(← checkArg f.api a (f.closureDomain p)) then none
    else f.readAndPushEvalBody p a

-- Actual local_type obtains immutable entry by node a; out-of-bounds modeled none.
def localBranch (ts : List (Option V)) (i : Nat) : Option V := do
  let t ← ts[i]?
  t

-- Actual Sort dispatch, with abstract level-ID operations.
def sortBranch (valid : V → Option Unit) (succ : V → V) (mkSort : V → V)
    (l : V) : Option V := do
  let _ ← valid l
  return mkSort (succ l)

-- Actual Const dispatch invokes const_use before const_type; monomorphic specialization.
def constBranch (useConst : V → Option Unit) (cached : V → Option V)
    (evalType : V → Option V) (c : V) : Option V := do
  let _ ← useConst c
  match cached c with
  | some t => some t
  | none => evalType c
end CoreTyping
"#).unwrap();
    println!("Six exact source blobs matched; recognized check_arg_v, complete check_app_shown control flow, normal check_app_v singleton specialization (both branches), ensure_pi/dom, Sort/FVar/Const dispatch and const_type.");
}