import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat}, ((((Nat.succ _x0) - ((1:Nat) % (Nat.succ _x0))) % (Nat.succ _x0)) = _x0) := by
  intro x0
  have certificate := Replay.arithmetic x0 ((1:Nat) % ((x0) + (1:Nat))) (((x0) + (1:Nat)) - ((1:Nat) % ((x0) + (1:Nat)))) ((((x0) + (1:Nat)) - ((1:Nat) % ((x0) + (1:Nat)))) % ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (1:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph ((x0) + (1:Nat)) ((1:Nat) % ((x0) + (1:Nat)))) (Peanlib.SubgraphSupport.modGraph (((x0) + (1:Nat)) - ((1:Nat) % ((x0) + (1:Nat)))) ((x0) + (1:Nat)))
  exact ( certificate )

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
