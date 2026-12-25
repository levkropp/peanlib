import FiniteExact
example : ∀ {n m l : Nat}, l ≤ n → ((List.Ico n m).filter fun x => l ≤ x) = List.Ico n m := Peanlib.ScopeIco.exact_filter_le_bot
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.filter_le_of_le_bot | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_filter_le_bot | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_filter_le_bot
