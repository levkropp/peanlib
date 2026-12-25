import FiniteExact
example : ∀ {m : Nat}, 0 < m → List.Ico (m-1) m = [m-1] := Peanlib.ScopeIco.exact_pred_singleton
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.pred_singleton | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_pred_singleton | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_pred_singleton
