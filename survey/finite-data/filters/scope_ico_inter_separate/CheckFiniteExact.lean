import FiniteExact
example : (n m l : Nat) → List.Ico n m ∩ List.Ico m l = [] := Peanlib.ScopeIco.exact_inter_separate
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.inter_consecutive | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_inter_separate | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_inter_separate
