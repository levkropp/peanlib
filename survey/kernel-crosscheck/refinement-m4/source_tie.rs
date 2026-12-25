use std::{env,fs,path::Path,process::Command};
fn main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(args.len(),3);
    let root=Path::new(&args[1]);
    for (rel, expected) in [
        ("engines/slean-kernel/src/kcheck/policy_research.rs","de9ee26dd346b02ada51377918e3736eb5db4e43"),
        ("engines/slean-term/src/decl.rs","ac9b983db9b9b478d4c1ef3af904ca8875c5c34e"),
        ("engines/slean-term/src/form.rs","5068aed46d883da3d4a8f5c1b9bf83225e35573a"),
        ("engines/slean-olean/src/ndjson/read.rs","d81b7538c2b876d7795d1be6f93dafd9a09362fe"),
        ("engines/slean-kernel/src/lib.rs","c2324df2d51c58e77e66cdf0802b656a7bc8c59b"),
    ] {
        let o=Command::new("git").current_dir(root).args(["hash-object",rel]).output().unwrap();
        assert!(o.status.success());
        assert_eq!(String::from_utf8(o.stdout).unwrap().trim(),expected,"source pin {rel}");
    }
    let source=fs::read_to_string(root.join("engines/slean-kernel/src/kcheck/policy_research.rs")).unwrap();
    let allowed=source.split("fn allowed(c: &ConstantInfo) -> bool {").nth(1).unwrap().split("fn strict_policy").next().unwrap();
    let compact: String=allowed.chars().filter(|c| !c.is_whitespace()).collect();
    let expected="matchc{ConstantInfo::Defn(d)=>d.safety==DefinitionSafety::Safe,ConstantInfo::Thm(_)=>true,ConstantInfo::Induct(d)=>!d.is_unsafe,ConstantInfo::Ctor(d)=>!d.is_unsafe,ConstantInfo::Rec(d)=>!d.is_unsafe,ConstantInfo::Axiom(_)|ConstantInfo::Quot(_)|ConstantInfo::Opaque(_)=>false,}}";
    assert_eq!(compact,expected);
    let first=source.split("while let Some(e) = todo.pop() {").nth(1).unwrap().split("    Ok(())").next().unwrap();
    let compact_loop:String=first.chars().filter(|c| !c.is_whitespace()).collect();
    let recognized=r#"if!allocated.contains(&e){returnErr("missingexpressionorproof".into());}if!seen.insert(e){continue;}letnode=export.store.expr(e);ifnode.has_mvar()||node.has_fvar(){returnErr("metavariableorfreevariable".into());}letv=export.store.expr_view(e);matchv{ExprView::Const(n,_)|ExprView::Proj(n,_,_)if!names.contains(&n)=>{returnErr("missingreferencedconstant".into());}ExprView::MVar(_)|ExprView::FVar(_)|ExprView::Str(_)=>{returnErr("outsidetherestrictedexpressionfragment".into());}_=>{}}todo.extend(v.subterms().into_iter().flatten());}"#;
    assert_eq!(compact_loop,recognized);
    // Limited source mapping for these recognized exact patterns.
    fs::write(&args[2],r#"namespace StrictExport
inductive Kind where
  | safeDef | unsafeDef | partialDef | theorem | safeInduct | unsafeInduct
  | safeCtor | unsafeCtor | safeRec | unsafeRec | axiom | quot | opaque
  deriving DecidableEq
def allowed : Kind → Bool
  | .safeDef | .theorem | .safeInduct | .safeCtor | .safeRec => true
  | _ => false
structure Node where
  admissible : Bool
  refs : List Nat
  children : List Nat
-- Source loop abstraction: read combines allocated membership and row projection.
-- Children/worklist are reversed relative to Vec's push/pop order.
def execVisit (ns : List Nat) (read : Nat → Option Node) :
    Nat → List Nat → List Nat → Option (List Nat)
  | _, seen, [] => some seen
  | 0, _, _::_ => none
  | f+1, seen, e::todo =>
    do
      let x ← read e
      if seen.contains e then execVisit ns read f seen todo else
      if x.admissible && x.refs.all (fun n => ns.contains n) then
        execVisit ns read f (e::seen) (x.children ++ todo)
      else none
end StrictExport
"#).unwrap();
    println!("Five exact source blobs matched; recognized declaration allowlist and exact worklist loop.");
}