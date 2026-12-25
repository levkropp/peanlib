import FiniteExact
example : ∀ {n m : Nat}, List.Ico n m = [] ↔ m ≤ n := Peanlib.ScopeIco.exact_empty_iff
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.eq_empty_iff | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_empty_iff | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_empty_iff
