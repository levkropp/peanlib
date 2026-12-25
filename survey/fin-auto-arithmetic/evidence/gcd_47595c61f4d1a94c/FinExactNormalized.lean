import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat} {_x1 : Fin _x0} {_x2 : Fin _x0}, (((_x1.val % (Nat.succ _x0)) < (_x2.val % (Nat.succ _x0))) ↔ (_x1.val < _x2.val)) := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val x2.val ((x1.val) % ((x0) + (1:Nat))) ((x2.val) % ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (x1.val) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (x2.val) ((x0) + (1:Nat))) ( x1.isLt ) ( x2.isLt )
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
