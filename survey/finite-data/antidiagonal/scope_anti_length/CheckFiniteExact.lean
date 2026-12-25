import FiniteExact
example : (n : Nat) → (List.Nat.antidiagonal n).length = n+1 := Peanlib.ScopeIco.anti_exact_length
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Nat.length_antidiagonal | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.anti_exact_length | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.anti_exact_length
