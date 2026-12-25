import FiniteExact
example : (a b : Nat) → List.range' a b 0 = List.replicate b a := Peanlib.ScopeIco.exact_range_zero_step
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.range'_0 | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_range_zero_step | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_range_zero_step
