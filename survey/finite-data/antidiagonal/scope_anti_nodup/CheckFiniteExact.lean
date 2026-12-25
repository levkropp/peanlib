import FiniteExact
example : (n : Nat) → List.Nodup (List.Nat.antidiagonal n) := Peanlib.ScopeIco.anti_exact_nodup
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Nat.nodup_antidiagonal | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.anti_exact_nodup | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.anti_exact_nodup
