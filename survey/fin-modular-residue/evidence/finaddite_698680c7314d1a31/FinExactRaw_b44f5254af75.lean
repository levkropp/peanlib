import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_b44f5254af75 : type_of% @Fin.val_add_eq_ite := by
  intro n a b
  have certificate := Replay.arithmetic n a.val b.val ((a.val+b.val)%n) ((a.val+b.val)-n) a.isLt b.isLt (Peanlib.SubgraphSupport.modGraph (a.val+b.val) n) (Peanlib.SubgraphSupport.subGraph (a.val+b.val) n)
  exact by
    split
    · rename_i h; exact certificate.1 h
    · rename_i h; exact certificate.2 (Nat.lt_of_not_ge h)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_b44f5254af75
