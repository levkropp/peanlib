import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_f03fe891aa9a : ∀ {n : Nat} [inst : NeZero n] {i : Fin n}, (0%(n+1)) < i.val ↔ (0%n) < i.val := by
  intro n inst i
  have certificate := Replay.arithmetic i.val
  exact Iff.intro (fun h => (Nat.zero_mod n).symm ▸ certificate.mp ((Nat.zero_mod (n+1)) ▸ h)) (fun h => (Nat.zero_mod (n+1)).symm ▸ certificate.mpr ((Nat.zero_mod n) ▸ h))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_f03fe891aa9a
