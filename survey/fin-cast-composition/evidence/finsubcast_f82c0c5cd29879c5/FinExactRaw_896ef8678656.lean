import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_896ef8678656 : type_of% @Fin.sub_castSucc_eq_castSucc_sub_of_le := by
  intro n a b h
  have certificate := Replay.arithmetic n (n+1) a.val b.val (n-b.val) ((n+1)-b.val) (a.val-b.val) ((n-b.val+a.val)%n) (((n+1)-b.val+a.val)%(n+1)) a.isLt (Nat.lt_succ_of_lt a.isLt) ((Peanlib.SubgraphSupport.subGraph n b.val).1 (Nat.le_of_lt b.isLt)) ((Peanlib.SubgraphSupport.subGraph (n+1) b.val).1 (Nat.le_trans h (Nat.le_of_lt (Nat.lt_succ_of_lt a.isLt)))) (Peanlib.SubgraphSupport.modGraph (n-b.val+a.val) n) (Peanlib.SubgraphSupport.modGraph ((n+1)-b.val+a.val) (n+1)) ((Peanlib.SubgraphSupport.subGraph a.val b.val).1 h)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_896ef8678656
