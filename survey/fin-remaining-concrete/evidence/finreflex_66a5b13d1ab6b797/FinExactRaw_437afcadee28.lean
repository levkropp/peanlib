import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_437afcadee28 : type_of% @Fin.cast_eq_zero := by
  intro k l ik il h x
  have certificate := Replay.arithmetic x.val
  exact Iff.intro (fun e => Fin.eq_of_val_eq ((certificate.mp ((congrArg Fin.val e).trans (Nat.zero_mod l))).trans (Nat.zero_mod k).symm)) (fun e => Fin.eq_of_val_eq ((certificate.mpr ((congrArg Fin.val e).trans (Nat.zero_mod k))).trans (Nat.zero_mod l).symm))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_437afcadee28
