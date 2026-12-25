import FiniteExact
example : (l : List Nat) → (n : Nat) → l.prod % n = (l.map (· % n)).prod % n := Peanlib.ScopeListSum.exact_prod_mod
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.prod_nat_mod | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeListSum.exact_prod_mod | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeListSum.exact_prod_mod
