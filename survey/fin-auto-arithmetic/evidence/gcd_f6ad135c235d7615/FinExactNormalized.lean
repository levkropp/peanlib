import GraphSupport
import Arithmetic
import Mathlib.Algebra.Group.Fin.Basic
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ (_x0 : Nat), ((⟨(((Nat.succ _x0) - (_x0 % (Nat.succ _x0))) % (Nat.succ _x0)), (Nat.mod_lt ((Nat.succ _x0) - (_x0 % (Nat.succ _x0))) (Nat.succ_pos _x0))⟩ : Fin (Nat.succ _x0)) = (⟨((1:Nat) % (Nat.succ _x0)), (Nat.mod_lt (1:Nat) (Nat.succ_pos _x0))⟩ : Fin (Nat.succ _x0))) := by
  intro x0
  have certificate := Replay.arithmetic x0 ((x0) % ((x0) + (1:Nat))) (((x0) + (1:Nat)) - ((x0) % ((x0) + (1:Nat)))) ((((x0) + (1:Nat)) - ((x0) % ((x0) + (1:Nat)))) % ((x0) + (1:Nat))) ((1:Nat) % ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (x0) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph ((x0) + (1:Nat)) ((x0) % ((x0) + (1:Nat)))) (Peanlib.SubgraphSupport.modGraph (((x0) + (1:Nat)) - ((x0) % ((x0) + (1:Nat)))) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (1:Nat) ((x0) + (1:Nat)))
  exact (Fin.eq_of_val_eq ( certificate ))

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
