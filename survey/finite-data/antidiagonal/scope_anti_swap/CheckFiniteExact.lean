import FiniteExact
example : ∀ {n : Nat}, (List.Nat.antidiagonal n).map Prod.swap = (List.Nat.antidiagonal n).reverse := Peanlib.ScopeIco.anti_exact_swap
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Nat.map_swap_antidiagonal | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.anti_exact_swap | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.anti_exact_swap
