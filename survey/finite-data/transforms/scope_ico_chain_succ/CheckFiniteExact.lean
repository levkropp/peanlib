import FiniteExact
example : (n m : Nat) → List.IsChain (fun a b => b = Nat.succ a) (List.Ico n m) := Peanlib.ScopeIco.exact_chain_succ
open Lean in
run_cmd do
  let env ← getEnv
  let some orig := env.find? `List.Ico.isChain_succ | throwError "Missing pinned source"
  let some port := env.find? `Peanlib.ScopeIco.exact_chain_succ | throwError "Missing saved exact proof"
  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"
#print axioms Peanlib.ScopeIco.exact_chain_succ
