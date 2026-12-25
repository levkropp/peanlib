import FiniteExact
example : ∀ {n m : Nat}, m ≤ n → List.Ico n m = [] := Peanlib.ScopeIco.exact_empty_of_le
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.eq_nil_of_le | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_empty_of_le | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_empty_of_le
