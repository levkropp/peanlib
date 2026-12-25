import FiniteExact
example : (n m : Nat) → List.Pairwise (· < ·) (List.Ico n m) := Peanlib.ScopeIco.exact_pairwise
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.pairwise_lt | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_pairwise | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_pairwise
