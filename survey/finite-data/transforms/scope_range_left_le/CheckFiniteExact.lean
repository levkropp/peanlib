import FiniteExact
example : ∀ {a b s x : Nat}, x ∈ List.range' a b s → a ≤ x := Peanlib.ScopeIco.exact_range_left_le
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.left_le_of_mem_range' | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_range_left_le | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_range_left_le
