import FiniteExact
example : ∀ {n m l : Nat}, l ≤ m → ((List.Ico n m).filter fun x => x < l) = List.Ico n l := Peanlib.ScopeIco.exact_filter_lt_of_ge
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.filter_lt_of_ge | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_filter_lt_of_ge | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_filter_lt_of_ge
