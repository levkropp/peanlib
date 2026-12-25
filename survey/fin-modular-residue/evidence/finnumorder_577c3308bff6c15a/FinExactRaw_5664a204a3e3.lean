import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5664a204a3e3 : type_of% @Fin.le_zero_iff' := by
  intro n inst k
  have certificate := Replay.arithmetic k.val
  exact Iff.intro (fun h => Fin.eq_of_val_eq ((certificate.mp ((Nat.zero_mod n) ▸ (show k.val ≤ 0%n from h))).trans (Nat.zero_mod n).symm)) (fun h => show k.val ≤ 0%n from (Nat.zero_mod n).symm ▸ certificate.mpr ((congrArg Fin.val h).trans (Nat.zero_mod n)))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_5664a204a3e3
