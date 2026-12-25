import FiniteExact
example : (n m l : Nat) → ((List.Ico n m).filter fun x => l ≤ x) = List.Ico (max n l) m := Peanlib.ScopeIco.exact_filter_le_max
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.filter_le | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_filter_le_max | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_filter_le_max
