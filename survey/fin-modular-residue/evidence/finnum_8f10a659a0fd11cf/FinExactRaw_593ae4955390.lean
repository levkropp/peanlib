import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_593ae4955390 : type_of% @Fin.val_pos_iff := by
  intro n inst a
  have certificate := Replay.arithmetic a.val
  exact Iff.intro (fun h => show 0%n<a.val from (Nat.zero_mod n).symm ▸ certificate.mp h) (fun h => certificate.mpr ((Nat.zero_mod n) ▸ (show 0%n<a.val from h)))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_593ae4955390
