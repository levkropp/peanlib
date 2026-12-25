import FiniteExact
example : List.Nat.antidiagonal 0 = [(0,0)] := Peanlib.ScopeIco.anti_exact_zero
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Nat.antidiagonal_zero | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.anti_exact_zero | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.anti_exact_zero
