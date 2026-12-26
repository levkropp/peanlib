import Replay
import NativeNatIota
import Lean
open Lean Lean4Lean CompactDependent TypedIota

def levelFrom (params : List Name) : Lean.Level → Option VLevel
  | .zero => some .zero
  | .succ a => return .succ (← levelFrom params a)
  | .max a b => return .max (← levelFrom params a) (← levelFrom params b)
  | .imax a b => return .imax (← levelFrom params a) (← levelFrom params b)
  | .param n => return .param (← params.findIdx? (· == n))
  | _ => none

def fromExpr (ps:List Name) : Lean.Expr → Option RExpr
  | .bvar i=>some (.bvar i)
  | .sort l=>return .sort (←levelFrom ps l)
  | .const n ls=>return .const n (←ls.mapM (levelFrom ps))
  | .app f a=>return .app (←fromExpr ps f) (←fromExpr ps a)
  | .lam _ A B _=>return .lam (←fromExpr ps A) (←fromExpr ps B)
  | .forallE _ A B _=>return .pi (←fromExpr ps A) (←fromExpr ps B)
  | .lit (.natVal n)=>some (.nat n)
  | _=>none

def lcode : VLevel → String
  | .zero=>".zero"
  | .param i=>s!"(.param {i})"
  | .succ l=>s!"(.succ {lcode l})"
  | .max a b=>s!"(.max {lcode a} {lcode b})"
  | .imax a b=>s!"(.imax {lcode a} {lcode b})"
def code : RExpr → String
  | .bvar i=>s!"(.bvar {i})"
  | .sort l=>s!"(.sort {lcode l})"
  | .nat n=>s!"(.nat {n})"
  | .const n ls=>s!"(.const `{n} [{",".intercalate (ls.map lcode)}])"
  | .app f a=>s!"(.app {code f} {code a})"
  | .lam A B=>s!"(.lam {code A} {code B})"
  | .pi A B=>s!"(.pi {code A} {code B})"

def closeLike : Nat → Expr → Expr → Option Expr
  | 0,_,body=>some body
  | n+1,.lam x a b bi,body=>return .lam x a (←closeLike n b body) bi
  | _,_,_=>none

def countLam : Expr → Nat
  | .lam _ _ b _=>countLam b+1
  | _=>0

def rawLhs (r:RecursorVal) (q:RecursorRule) (c:ConstructorVal) : Option Expr := do
  if r.numParams=0 && r.numIndices=0 && c.numParams=0 && c.levelParams.isEmpty then
    let first:=r.numMotives+r.numMinors
    let total:=first+q.nfields
    if countLam q.rhs=total then
      let pre:=(List.range first).map fun i=>Expr.bvar (total-1-i)
      let fields:=(List.range q.nfields).map fun i=>Expr.bvar (q.nfields-1-i)
      let major:=mkAppN (.const q.ctor []) fields.toArray
      closeLike total q.rhs (mkAppN (.const r.name (r.levelParams.map Level.param)) (pre++[major]).toArray)
    else none
  else none

set_option maxHeartbeats 1000000 in
run_cmd do
  let e ← getEnv
  let groups := [(`Peanis.Term,`Peanis.Term.rec),(`Peanis.Form,`Peanis.Form.rec)]
  let mut decls : List String := []
  let mut rules : List String := []
  for (ind,recName) in groups do
    let some (.inductInfo iv):=e.find? ind | throwError "missing {ind}"
    let some (.recInfo r):=e.find? recName | throwError "missing {recName}"
    let names:=ind::iv.ctors++[recName]
    for n in names do
      let some ci:=e.find? n | throwError "missing signature {n}"
      unless (←collectAxioms n).isEmpty do throwError "dependency axioms {n}"
      let some t:=fromExpr ci.levelParams ci.type | throwError "unsupported signature {n}"
      unless ProbeAuthority.rawExpr ci.levelParams (erase t) |> fun q=> DeltaAuthority.exprRead ci.levelParams q=some (erase t) do
        throwError "signature reify mismatch"
      decls:=decls++[s!"  (`{n},⟨{ci.levelParams.length},{code t}⟩)"]
      logInfo m!"{n}: exact stock type, zero axioms"
    unless !r.isUnsafe && !r.k && r.numParams==0 && r.numIndices==0 &&
      r.numMotives==1 && r.rules.length==iv.ctors.length && r.numMinors==iv.ctors.length && r.levelParams.length==1 do
      throwError "not supported ordinary recursor {recName}"
    for (q,i) in r.rules.zipIdx do
      let some (.ctorInfo c):=e.find? q.ctor | throwError "missing constructor {q.ctor}"
      unless c.induct==ind && c.numParams==0 && c.numFields==q.nfields && iv.ctors[i]?==some q.ctor do
        throwError "constructor metadata mismatch"
      let some lhs:=rawLhs r q c | throwError "cannot construct exact source LHS"
      let .ok lt:=Kernel.check e {} lhs | throwError "stock lhs illtyped"
      let .ok rt:=Kernel.check e {} q.rhs | throwError "stock rhs illtyped"
      let .ok true:=Kernel.isDefEq e {} lt rt | throwError "stock equation type mismatch"
      let .ok true:=Kernel.isDefEq e {} lhs q.rhs | throwError "stock equation not definitional"
      let some ty:=fromExpr r.levelParams rt | throwError "cannot reify actual rule type"
      let some l:=fromExpr r.levelParams lhs | throwError "cannot reify lhs"
      let some rr:=fromExpr r.levelParams q.rhs | throwError "cannot reify rhs"
      rules:=rules++[s!"  ⟨`{recName},{i},`{q.ctor},{q.nfields},{r.numMinors},⟨{r.levelParams.length},{code ty},{code l},{code rr}⟩⟩"]
      logInfo m!"{recName}/{q.ctor}: ordinal={i}, fields={q.nfields}, exact stock raw RHS/type and assembled closed LHS kernel-defeq"
  let out:="import NativeNatIota\nopen Lean4Lean CompactDependent TypedIota\nnamespace FormTermData\nstructure Entry where\n  recName : Name\n  ordinal : Nat\n  ctor : Name\n  fields : Nat\n  minors : Nat\n  rule : TypedIota.Rule\ndef decls : List (Name×RConstant) := [\n"++",\n".intercalate decls++"\n]\ndef entries : List Entry := [\n"++",\n".intercalate rules++"\n]\nend FormTermData\n"
  IO.FS.writeFile "FormTermData.lean" out
