import FiniteExact
example : (n : Nat) → List.Ico 0 n = List.range n := Peanlib.ScopeIco.exact_zero_bot
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.zero_bot | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_zero_bot | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_zero_bot
