import FiniteExact
example : ∀ {n : Nat} {x : Nat × Nat}, x ∈ List.Nat.antidiagonal n ↔ x.1+x.2=n := Peanlib.ScopeIco.anti_exact_mem
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Nat.mem_antidiagonal | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.anti_exact_mem | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.anti_exact_mem
