import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {n : Nat} {a b : Fin (n+1)}, a.val < b.val → (a.val + 1%(n+1))%(n+1) ≤ b.val := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1.val x2.val ((1:Nat) % ((x0) + (1:Nat))) (((x1.val) + ((1:Nat) % ((x0) + (1:Nat)))) % ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (1:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph ((x1.val) + ((1:Nat) % ((x0) + (1:Nat)))) ((x0) + (1:Nat))) ( x1.isLt ) ( x2.isLt ) ( x3 )
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
