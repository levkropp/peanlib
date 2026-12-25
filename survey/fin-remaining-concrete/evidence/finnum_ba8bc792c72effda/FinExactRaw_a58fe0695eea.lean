import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a58fe0695eea : type_of% @Fin.castLE_natCast := by
  intro m n inst h a
  have certificate := Replay.arithmetic n (a%m) ((a%m)%n) (Nat.lt_of_lt_of_le (Nat.mod_lt a (Nat.pos_of_ne_zero inst.out)) h) (Peanlib.SubgraphSupport.modGraph (a%m) n)
  exact Fin.eq_of_val_eq certificate.symm
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_a58fe0695eea
