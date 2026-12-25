import FiniteExact
example : ∀ {n : Nat}, List.Ico n (n+1) = [n] := Peanlib.ScopeIco.exact_succ_singleton
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.succ_singleton | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_succ_singleton | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_succ_singleton
