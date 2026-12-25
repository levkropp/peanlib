import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_ba1852240dad : type_of% @Fin.sub_castAdd_eq_castAdd_sub_of_le := by
  intro m n a b h
  have certificate := Replay.arithmetic n (n+m) a.val b.val (n-b.val) ((n+m)-b.val) (a.val-b.val) ((n-b.val+a.val)%n) (((n+m)-b.val+a.val)%(n+m)) a.isLt (Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right n m)) ((Peanlib.SubgraphSupport.subGraph n b.val).1 (Nat.le_of_lt b.isLt)) ((Peanlib.SubgraphSupport.subGraph (n+m) b.val).1 (Nat.le_trans h (Nat.le_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right n m))))) (Peanlib.SubgraphSupport.modGraph (n-b.val+a.val) n) (Peanlib.SubgraphSupport.modGraph ((n+m)-b.val+a.val) (n+m)) ((Peanlib.SubgraphSupport.subGraph a.val b.val).1 h)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_ba1852240dad
