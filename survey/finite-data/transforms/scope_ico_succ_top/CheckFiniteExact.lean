import FiniteExact
example : ∀ {n m : Nat}, n ≤ m → List.Ico n (m+1) = List.Ico n m ++ [m] := Peanlib.ScopeIco.exact_succ_top
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.succ_top | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_succ_top | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_succ_top
