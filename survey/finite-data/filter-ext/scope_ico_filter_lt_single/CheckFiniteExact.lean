import FiniteExact
example : ∀ {n m : Nat}, n < m → ((List.Ico n m).filter fun x => x < n+1) = [n] := Peanlib.ScopeIco.exact_filter_lt_single
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.filter_lt_of_succ_bot | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_filter_lt_single | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_filter_lt_single
