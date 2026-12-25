import FiniteExact
example : (n a b : Nat) → n < a ∨ b ≤ n ∨ n ∈ List.Ico a b := Peanlib.ScopeIco.exact_trichotomy
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.trichotomy | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_trichotomy | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_trichotomy
