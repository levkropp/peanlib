import Replay
import CompactNat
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

def inferTrace (ve : REnv) (u : Nat) (g : List RExpr) : RExpr → Except String RExpr
  | .nat _ => if natReady ve then .ok (.const ``Nat []) else .error "Nat signature not ready"
  | .bvar i => match lookupR g i with | some t => .ok t | none => .error s!"bvar {i} absent"
  | .sort l => if l.WF u then .ok (.sort (.succ l)) else .error s!"level scope: {showLevel l}"
  | .const c ls => do
    let some ci := ve c | throw s!"constant signature absent/unsupported: {c}"
    if ls.length == ci.uvars && levelsWF u ls then .ok (instL ls ci.type) else .error s!"const level arity/scope {c}"
  | .app f a => do
    let ft ← inferTrace ve u g f
    let .pi A B := ft | throw s!"expected Pi, got {showR ft}"
    let t ← inferTrace ve u g a
    if t = A then .ok (inst a B 0) else
      .error s!"conversion mismatch: expected {(showR A).take 1200}; actual {(showR t).take 1200}; arg {(showR a).take 300}"
  | .lam A body => do
    let .sort _ ← inferTrace ve u g A | throw "lambda domain not sort"
    let B ← inferTrace ve u (A::g) body
    .ok (.pi A B)
  | .pi A B => do
    let .sort l ← inferTrace ve u g A | throw "Pi domain not sort"
    let .sort m ← inferTrace ve u (A::g) B | throw "Pi codomain not sort"
    .ok (.sort (.imax l m))
def diagnose (ve : REnv) (c : ConstantInfo) : String := Id.run do
  let some ty := fromExprR c.levelParams c.type | return "type syntax"
  let some value := c.value? true | return "missing proof"
  let some v := fromExprR c.levelParams value | return "value syntax"
  let u := c.levelParams.length
  let rt := inferTrace ve u [] ty
  let .ok (.sort l) := rt | return s!"type inference: {repr (rt.map showR)}"
  if !decide (l.WF u) || !decide (l ≈ .zero) then return "non-Prop"
  let rv := inferTrace ve u [] v
  let .ok t := rv | return s!"value inference: {repr (rv.map showR)}"
  if t != ty then return "conversion"
  return "accepted under stock signature"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  -- Explicit diagnostic: arbitrary stock signatures assumed here, not closure certification.
  let ve : REnv := fun n => (env.find? n).bind fromConstantR
  for n in [``Replay.exportedNegative,``Replay.verified] do
    let some c := env.find? n | throwError "missing {n}"
    logInfo m!"{n}: {diagnose ve c}"