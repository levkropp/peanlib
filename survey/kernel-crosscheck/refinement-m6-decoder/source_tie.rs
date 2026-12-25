//! Research-only narrow source recognizer, not a general Rust/MIR verifier.
use std::{env,fs,path::Path,process::Command};
fn compact(s:&str)->String{s.chars().filter(|c|!c.is_whitespace()).collect()}
fn pinned(root:&Path,rel:&str,id:&str){
    let p=Command::new("git").current_dir(root).args(["hash-object",rel]).output().unwrap();
    assert!(p.status.success(),"git hash-object {rel}");
    assert_eq!(String::from_utf8(p.stdout).unwrap().trim(),id,"source pin {rel}");
}
fn main(){
    let args:Vec<String>=env::args().collect();
    assert_eq!(args.len(),3,"usage: source_tie <exact checkout> <generated model directory>");
    let root=Path::new(&args[1]);let out=Path::new(&args[2]);
    let head=Command::new("git").current_dir(root).args(["rev-parse","HEAD"]).output().unwrap();
    assert!(head.status.success());
    assert_eq!(String::from_utf8(head.stdout).unwrap().trim(),"a4a914958b8daf0f66f02625f6a7455b61d6ac00");
    for (file,id) in [
      ("engines/slean-olean/src/ndjson/restricted.rs","ce99e6200865881a5cf6ddf1c3bafbc805cf357f"),
      ("engines/slean-olean/src/ndjson/binding_order.rs","850695b89430734a71cb496c0389e8cdbe67b0be"),
      ("engines/slean-olean/src/ndjson/mod.rs","7e65bf26aff48b510854610483ac90f19bd07616"),
      ("engines/slean-kernel/src/kcheck/policy_binding_research.rs","362ef0dcb1981d13e84db9745a1dfc17820eb0e6"),
      ("engines/slean-kernel/src/kcheck/mod.rs","87bff567c4b8bcb283eedd1b4c46907f0de6f38f"),
      ("engines/slean-olean/src/ndjson/parse.rs","04b27be8695e8256058a841aa9a803103df3fe5e"),
      ("engines/slean-olean/src/ndjson/write.rs","bbe211cc6345c09f756539eb7305a9d9e538abc4"),
      ("engines/slean-term/src/decl.rs","ac9b983db9b9b478d4c1ef3af904ca8875c5c34e"),
      ("engines/slean-term/src/terms.rs","0ced1232a25b0664dd673fb79241434d625131a9"),
      ("engines/slean-term/src/store.rs","db42e6c885c6e9c50387efe40a4785c78773529d"),
      ("engines/slean-term/src/mapped.rs","6cb832b3ea4a574ac60f9dbd84a75e83d0be9d66"),
      ("engines/slean-term/src/node.rs","91f7e81c9adc09ae543dedbd69a9ffa958820ea4"),
      ("engines/slean-term/src/form.rs","5068aed46d883da3d4a8f5c1b9bf83225e35573a"),
      ("engines/slean-base/src/json.rs","968f5f536b81d32b4a959c842ac5696cc6198c6a"),
      ("engines/slean-kernel/src/lib.rs","c2324df2d51c58e77e66cdf0802b656a7bc8c59b"),
    ] {pinned(root,file,id);}
    let gate=compact(&fs::read_to_string(root.join("engines/slean-olean/src/ndjson/binding_order.rs")).unwrap());
    let gate_body=gate.split("pubfnaccept(&mutself,event:&Event)->bool{").nth(1).expect("accept source");
    assert_eq!(gate_body,"if!event.refs.iter().all(|(kind,id)|*id<self.0[*kindasusize]){returnfalse;}ifletSome((kind,id))=event.publish{letk=kindasusize;ifid!=self.0[k]||id>=(1u64<<31){returnfalse;}self.0[k]=id+1;}true}}");
    assert!(gate.contains("pubenumKind{Name=0,Level=1,Expr=2,}"));
    assert!(gate.contains("pubfnnew()->Self{Self([1,1,0])}"));
    let source=compact(&fs::read_to_string(root.join("engines/slean-olean/src/ndjson/restricted.rs")).unwrap());
    let push=source.split("fnpush(&mutself,i:u64,v:T)->Result<()>{").nth(1).expect("push source").split("fninverse").next().unwrap();
    assert_eq!(push,r#"ifindex(i)?!=self.values.len()||!self.ids.insert(v){returnfail("non-denseserializedindexoraliasedinternalidentifier");}self.values.push(v);self.reverse.insert(v,i);Ok(())}"#);
    let zipped=source.split("fnverify_rows<I:Copy,T>(ids:&[I],rows:&[T],mutmatches:implFnMut(I,&T)->bool)->bool{").nth(1).expect("readback source").split("fnget_row").next().unwrap();
    assert_eq!(zipped,"ids.len()==rows.len()&&ids.iter().zip(rows).all(|(&i,row)|matches(i,row))}");
    for witness in [
       "refs.push((N,*pre));Some((N,*id))",
       "LRec::Succ(a)=>refs.push((L,a))",
       "LRec::Max(a,b)|LRec::IMax(a,b)=>refs.extend([(L,a),(L,b)])",
       "LRec::Param(n)=>refs.push((N,n))",
       "ERec::Sort(l)=>refs.push((L,l))",
       "ERec::Const(n,ls)=>{refs.push((N,n));refs.extend(ar.nums(ls).iter().map(|&l|(L,l)));}",
       "ERec::App(f,a)=>refs.extend([(E,f),(E,a)])",
       "ERec::Lam(n,t,b,_)|ERec::Pi(n,t,b,_)=>{refs.extend([(N,n),(E,t),(E,b)])}",
       "ERec::Let(n,t,v,b,_)=>refs.extend([(N,n),(E,t),(E,v),(E,b)])",
       "ERec::Proj(n,_,e)=>refs.extend([(N,n),(E,e)])",
       "ERec::MData(e)=>refs.push((E,e))",
       "refs.extend(c.names().map(|&n|(N,n)));refs.extend(c.exprs().map(|e|(E,e)));",
       "ifns!=self.maps.names.ids||es!=self.maps.exprs.ids||ls!=self.maps.levels.ids",
       "ifmapped.clone().map(&mutInverse(&self.maps))?!=d",
       "ifout.as_slice()!=line",
       "s.final_check(&store)?;reencode_bound(&s,&store,candidate)?;",
       r#"ifcandidate!=expected{returnfail("exportbytesdifferfromexpected");}"#,
    ] {assert!(source.contains(witness),"missing reviewed semantic row mapping {witness}");}
    let flow=source.split("pubfnread_bound(").nth(1).expect("bound decoder");
    let stage=["canonical(&r,&ar,line)?","order.accept(&event(&r,&ar)?)","s.record(&mutb,r,&ar)?","store.freeze()","s.final_check(&store)?","reencode_bound(&s,&store,candidate)?","s.matches_target(id,target)?"];
    let mut prior=0;
    for token in stage {let at=flow.find(token).expect(token);assert!(at>=prior,"misordered binding stage {token}");prior=at;}
    let policy=compact(&fs::read_to_string(root.join("engines/slean-kernel/src/kcheck/policy_binding_research.rs")).unwrap());
    assert!(policy.contains("letbound=restricted::read_bound(candidate,expected,target)?;letexport=bound.export;strict_policy(&export,bound.target)?;"));
    assert!(policy.contains("letreport=crate::nbe::check_export_nbe(&export.store,&export.decls,&options);"));
    assert!(policy.contains("ifreport.result.is_err()||!report.errors.is_empty()"));
    fs::create_dir_all(out).unwrap();
    fs::write(out.join("OrderModel.lean"),r##"import Lean
namespace DecoderBinding

inductive Kind where
  | name | level | expr
  deriving DecidableEq, Repr

structure Counts where
  name : Nat
  level : Nat
  expr : Nat
  deriving DecidableEq, Repr

def Counts.get (s : Counts) : Kind → Nat
  | .name => s.name
  | .level => s.level
  | .expr => s.expr

def Counts.put (s : Counts) (k : Kind) (n : Nat) : Counts :=
  match k with
  | .name => {s with name := n}
  | .level => {s with level := n}
  | .expr => {s with expr := n}

@[simp] theorem get_put_same (s : Counts) (k : Kind) (n : Nat) :
    (s.put k n).get k = n := by cases k <;> rfl

@[simp] theorem get_put_other (s : Counts) (k l : Kind) (n : Nat) (h : l ≠ k) :
    (s.put k n).get l = s.get l := by
  cases k <;> cases l <;> simp_all [Counts.get,Counts.put]

structure Event where
  refs : List (Kind × Nat)
  publish : Option (Kind × Nat)
  deriving DecidableEq, Repr

def initial : Counts := ⟨1,1,0⟩

def referenceOK (s : Counts) (r : Kind × Nat) : Bool :=
  decide (r.2 < s.get r.1)

-- Exact typed reference / publication abstraction of binding_order.rs::Counts.accept.
-- Rust's u64 addition is safe because accepted id < 2^31.
def step (s : Counts) (e : Event) : Option Counts :=
  if e.refs.all (referenceOK s) then
    match e.publish with
    | none => some s
    | some (k,i) => if i = s.get k ∧ i < 2^31 then some (s.put k (i+1)) else none
  else none

def run : Counts → List Event → Option Counts
  | s, [] => some s
  | s, e::rest => (step s e).bind (fun t => run t rest)

end DecoderBinding

"##).unwrap();
    fs::write(out.join("BindingModel.lean"),r##"import Lean
namespace DecoderBinding

def appendId (ids : List Nat) (i v : Nat) : Option (List Nat) :=
  if i = ids.length ∧ v ∉ ids then some (ids ++ [v]) else none

def readback {α : Type} [DecidableEq α] (actual : Nat → Option α) :
    List Nat → List α → Bool
  | [], [] => true
  | i::is, r::rs => decide (actual i = some r) && readback actual is rs
  | _, _ => false

def allocatedExact (ids live : List Nat) : Bool :=
  ids.all live.contains && live.all ids.contains

end DecoderBinding
"##).unwrap();
    println!("15 exact Rust source blobs pinned; recognized typed publication gate, append/inverse, exact row zip, typed references, canonical frozen reencode, and full-policy caller. Generated stock Lean models.");
}
