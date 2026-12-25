import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat} {_x1 : Nat} {_x2 : (_x1 < (Nat.succ (Nat.succ _x0)))}, (((⟨_x1, _x2⟩ : Fin (Nat.succ (Nat.succ _x0))) = (⟨((1:Nat) % (Nat.succ (Nat.succ _x0))), (Nat.mod_lt (1:Nat) (Nat.succ_pos (Nat.succ _x0)))⟩ : Fin (Nat.succ (Nat.succ _x0)))) ↔ (_x1 = (1:Nat))) := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1 ((1:Nat) % ((x0) + (2:Nat))) (Peanlib.SubgraphSupport.modGraph (1:Nat) ((x0) + (2:Nat))) ( x2 )
  exact (Iff.intro (fun h0 => ( ( certificate ).mp (by have fin_value_equality := congrArg Fin.val ( h0 ); exact fin_value_equality) )) (fun h0 => (Fin.eq_of_val_eq ( ( certificate ).mpr ( h0 ) ))))

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
