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

def diagnose (ve : REnv) (c : ConstantInfo) : String := Id.run do
  let some ty := fromExprR c.levelParams c.type | return "type syntax"
  let some value := c.value? true | return "missing proof"
  let some v := fromExprR c.levelParams value | return "value syntax"
  let u := c.levelParams.length
  let some (.sort l) := inferR ve u [] ty | return "type inference"
  if !decide (l.WF u) || !decide (l ≈ .zero) then return "non-Prop"
  let some t := inferR ve u [] v | return "value inference"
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