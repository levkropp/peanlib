import Replay
import CompactNat
import Conversion
open Lean Lean4Lean RestrictedDependent CompactDependent
def levelFrom (params : List Name) : Lean.Level → Option VLevel
  | .zero => some .zero
  | .succ a => return .succ (← levelFrom params a)
  | .max a b => return .max (← levelFrom params a) (← levelFrom params b)
  | .imax a b => return .imax (← levelFrom params a) (← levelFrom params b)
  | .param n => return .param (← params.findIdx? (· == n))
  | .mvar _ => none

def fromExprR (params : List Name) : Lean.Expr → Option RExpr
  | .bvar i => some (.bvar i)
  | .sort l => return .sort (← levelFrom params l)
  | .const n ls => return .const n (← ls.mapM (levelFrom params))
  | .app a b => return .app (← fromExprR params a) (← fromExprR params b)
  | .lam _ a b _ => return .lam (← fromExprR params a) (← fromExprR params b)
  | .forallE _ a b _ => return .pi (← fromExprR params a) (← fromExprR params b)
  | .lit (.natVal n) => some (.nat n)
  | _ => none

def fromConstantR (c : ConstantInfo) : Option RConstant := do
  return ⟨c.levelParams.length, ← fromExprR c.levelParams c.type⟩


open TypedConversion
def fromDefinition (c : ConstantInfo) : Option RDef := do
  let .defnInfo d := c | none
  return ⟨d.levelParams.length, ← fromExprR d.levelParams d.type, ← fromExprR d.levelParams d.value⟩
def diagEnv (env : Environment) : CheckEnv :=
  ⟨fun n => (env.find? n).bind fromConstantR,fun n => (env.find? n).bind fromDefinition⟩

def isReceipt (n : Name) : Bool := Name.isPrefixOf `Replay (privateToUserName n)

def baseEnv (env : Environment) : CheckEnv :=
  ⟨fun n => if isReceipt n then none else (env.find? n).bind fromConstantR,
    fun n => if isReceipt n then none else (env.find? n).bind fromDefinition⟩

def fromDeclBody (c : ConstantInfo) : Option RDef := do
  let v ← c.value? true
  return ⟨c.levelParams.length, ← fromExprR c.levelParams c.type, ← fromExprR c.levelParams v⟩

def showLevel : VLevel → String
  | .zero => "0"
  | .param i => s!"u{i}"
  | .succ l => s!"(s {showLevel l})"
  | .max a b => s!"(max {showLevel a} {showLevel b})"
  | .imax a b => s!"(imax {showLevel a} {showLevel b})"
def showR : RExpr → String
  | .nat n => s!"#{n}"
  | .bvar i => s!"@{i}"
  | .sort l => s!"Sort {showLevel l}"
  | .const n us => s!"{n}[{String.intercalate "," (us.map showLevel)}]"
  | .app f a => s!"({showR f} {showR a})"
  | .lam a b => s!"(fun:{showR a} => {showR b})"
  | .pi a b => s!"(Pi:{showR a} => {showR b})"

partial def traceC (C : CheckEnv) (u : Nat) (g : List RExpr) (e : RExpr) : String := Id.run do
  if (inferC C u g 1024 e).isSome then return "ok"
  match e with
  | .app f a =>
    let some hf := inferC C u g 1024 f | return traceC C u g f
    let some pf := forcePi C u g 1024 f hf | return s!"head non-Pi: {(showR hf.type).take 1200}"
    let A := pf.domain
    let some ha := inferC C u g 1024 a | return traceC C u g a
    if (convertArgument C u g 1024 a A ha).isNone then
      return s!"failed argument conversion: expected {(showR A).take 1600}; actual {(showR ha.type).take 1600}; arg {(showR a).take 500}"
    return "unknown application failure"
  | .lam A b =>
    if (inferC C u g 1024 A).isNone then return traceC C u g A
    return traceC C u (A::g) b
  | .pi A B =>
    if (inferC C u g 1024 A).isNone then return traceC C u g A
    return traceC C u (A::g) B
  | _ => return s!"failed leaf {(showR e).take 1000}"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut C := baseEnv env
  for n in [``Replay.target,``Replay.certificate,``Replay.part0] do
    let some c := env.find? n | throwError "missing"
    let some d := fromDeclBody c | throwError "syntax"
    let some a := admitDefinition C 1024 n d | throwError "definition rejected {n}"
    C := addAdmitted C n d a
  let dt := RExpr.app (.const ``DecidableEq [.succ .zero]) (.const ``Bool [])
  logInfo m!"DecidableEq translated def={(C.defs ``DecidableEq).isSome}, inferred type={repr ((inferR C.sig 0 [] dt).map showR)}"
  if let some (.sort l) := inferR C.sig 0 [] dt then
    let mut e := dt
    for _ in [:5] do
      logInfo m!"current: {(showR e).take 500}, type={repr ((inferR C.sig 0 [] e).map showR)}"
      match headStep C 0 [] e (.sort l) with
      | none => logInfo "head step refused"; break
      | some p => e := p.next
  for n in [``Replay.goalOk._proof_1,``Replay.result0._proof_1] do
    let some c := env.find? n | throwError "missing"
    let some d := fromDeclBody c | throwError "syntax"
    logInfo m!"{n} TYPE: {traceC C d.uvars [] d.type}"
    logInfo m!"{n} BODY: {traceC C d.uvars [] d.body}"