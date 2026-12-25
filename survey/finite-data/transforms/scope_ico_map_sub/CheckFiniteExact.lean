import FiniteExact
example : (n m k : Nat) → k ≤ n → ((List.Ico n m).map fun x => x-k) = List.Ico (n-k) (m-k) := Peanlib.ScopeIco.exact_map_sub
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.map_sub | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_map_sub | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_map_sub
