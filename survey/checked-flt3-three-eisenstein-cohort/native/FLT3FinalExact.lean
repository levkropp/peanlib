import Mathlib.NumberTheory.FLT.Three
import EisensteinFLTThreeFormal
namespace Peanlib.FLT3FinalExact

theorem cubePow (a:Nat) : Nat.pow a 3 = a*a*a := by
  change 1*a*a*a=a*a*a
  rw [Nat.one_mul]

theorem multiplicationForm (a b c:Nat) (ha:a≠0) (hb:b≠0) (hc:c≠0) :
    a*a*a+b*b*b≠c*c*c :=
  Peanlib.EisensteinFLTThreeFormal.exportedNegative a b c ha hb hc

theorem exact : ∀ (a b c : Nat), a ≠ 0 → b ≠ 0 → c ≠ 0 → Nat.pow a 3 + Nat.pow b 3 ≠ Nat.pow c 3 := by
  intro a b c ha hb hc eq
  rw [cubePow a,cubePow b,cubePow c] at eq
  exact multiplicationForm a b c ha hb hc eq

end Peanlib.FLT3FinalExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `fermatLastTheoremThree
  let proof := `Peanlib.FLT3FinalExact.exact
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo saved) := env.find? proof | throwError "saved theorem missing"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "exact source type mismatch"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  logInfo m!"exact full pinned source type {source}"
#print axioms Peanlib.FLT3FinalExact.exact
