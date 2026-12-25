import FiniteExact
example : ∀ {n : Nat}, List.Nat.antidiagonal (n+2) = (0,n+2) :: (List.Nat.antidiagonal n).map (Prod.map Nat.succ Nat.succ) ++ [(n+2,0)] := Peanlib.ScopeIco.anti_exact_succ_both
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Nat.antidiagonal_succ_succ' | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.anti_exact_succ_both | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.anti_exact_succ_both
