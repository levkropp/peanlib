import FiniteExact
example : ∀ {n m l : Nat}, l ∈ List.Ico n m ↔ n ≤ l ∧ l < m := Peanlib.ScopeIco.exact_mem
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.mem | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_mem | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_mem
