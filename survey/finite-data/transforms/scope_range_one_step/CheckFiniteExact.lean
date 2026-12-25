import FiniteExact
example : ∀ {n m : Nat} (i) (H : i < (List.range' n m).length), (List.range' n m)[i] = n+i := Peanlib.ScopeIco.exact_range_one_step
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.getElem_range'_1 | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_range_one_step | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_range_one_step
