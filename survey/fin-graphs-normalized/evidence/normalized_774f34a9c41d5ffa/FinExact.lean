import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {n : Nat} {p i : Fin n}, p.val < i.val → i.castSucc ≠ ⟨0,Nat.succ_pos n⟩ := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1.val x2.val ((0:Nat) % ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (0:Nat) ((x0) + (1:Nat))) ( x1.isLt ) ( x2.isLt ) ( x3 )
  exact (fun h0 => ( certificate ) (by have fin_value_equality := congrArg Fin.val ( h0 ); exact fin_value_equality))
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
