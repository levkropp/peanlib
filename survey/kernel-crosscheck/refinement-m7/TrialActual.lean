import Audit
import Dependent
open Lean Lean4Lean RestrictedDependent

def fromLevel (params : List Name) : Lean.Level → Option VLevel
  | .zero => some .zero
  | .succ a => return .succ (← fromLevel params a)
  | .max a b => return .max (← fromLevel params a) (← fromLevel params b)
  | .imax a b => return .imax (← fromLevel params a) (← fromLevel params b)
  | .param n => return .param (← params.findIdx? (· == n))
  | .mvar _ => none

def fromExpr (params : List Name) : Lean.Expr → Option VExpr
  | .bvar i => some (.bvar i)
  | .sort l => return .sort (← fromLevel params l)
  | .const n ls => return .const n (← ls.mapM (fromLevel params))
  | .app a b => return .app (← fromExpr params a) (← fromExpr params b)
  | .lam _ a b _ => return .lam (← fromExpr params a) (← fromExpr params b)
  | .forallE _ a b _ => return .forallE (← fromExpr params a) (← fromExpr params b)
  | _ => none

def fromConstant (c : ConstantInfo) : Option VConstant := do
  return ⟨c.levelParams.length, ← fromExpr c.levelParams c.type⟩

/-- Diagnostic only: trust every stock environment signature, not a new
well-formedness/axiom policy. This tests restricted checker admission upper bound. -/
def diagnose (ve : VEnv) (c : ConstantInfo) : String := Id.run do
  let some ty := fromExpr c.levelParams c.type | return "type syntax"
  let some value := c.value? true | return "missing proof"
  let some v := fromExpr c.levelParams value | return "value syntax"
  let u := c.levelParams.length
  let some (.sort l) := RestrictedDependent.infer ve u [] ty | return "type inference"
  if !decide (l.WF u) || !decide (l ≈ .zero) then return "non-Prop"
  let some t := RestrictedDependent.infer ve u [] v | return "value inference"
  if t != ty then return "conversion"
  return "accepted under stock signature"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let ve : VEnv := ⟨fun n => (env.find? n).bind fromConstant, fun _ => False⟩
  let mut counts : Std.HashMap String Nat := {}
  for (n,c) in env.constants do
    let name := privateToUserName n
    if (Name.isPrefixOf `Peanis name || Name.isPrefixOf `Examples name) && c.isTheorem then
      let tag := diagnose ve c
      counts := counts.insert tag (counts.getD tag 0 + 1)
      if name == `Examples.zero_add || name == `Examples.zero_add_nat || name == `Peanis.Mertens.closed then
        logInfo m!"{name}: {tag}"
      if tag == "accepted under stock signature" then logInfo m!"accepted: {name}"
  logInfo m!"dependent checker conditional counts: {repr counts.toList}"