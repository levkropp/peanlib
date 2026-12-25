import FiniteExact
example : (n m k : Nat) → (List.Ico n m).map (k + ·) = List.Ico (n+k) (m+k) := Peanlib.ScopeIco.exact_map_add
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.map_add | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_map_add | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_map_add
