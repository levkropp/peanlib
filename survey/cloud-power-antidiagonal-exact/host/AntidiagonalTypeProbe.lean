import Mathlib.NumberTheory.Divisors
import Mathlib.Data.List.NatAntidiagonal
import Lean.Util.CollectAxioms
open Lean Elab Command
def divisorFilter (n:Nat) : List Nat→List (Nat×Nat) := List.filterMap (fun x=>let y:=n/x; if x*y=n then some (x,y) else none)
def divisorPairList (n:Nat) := divisorFilter n (List.range' 1 n)
abbrev Candidate := ∀ {q:Nat}, 1<q → ∀ k:Nat, ∀ ⦃x:Nat×Nat⦄, x ∈ (List.Nat.antidiagonal k).map (fun v=>(Nat.pow q v.1,Nat.pow q v.2)) → x∈divisorPairList (Nat.pow q k)
run_cmd do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.antidiagonal_map_subset_divisorsAntidiagonal_pow | throwError "missing source"
  let .ok b := Kernel.isDefEq env {} raw.type (mkConst `Candidate) | throwError "kernel failure"
  IO.println b
  IO.println (←collectAxioms `Candidate)
  IO.println raw.type
