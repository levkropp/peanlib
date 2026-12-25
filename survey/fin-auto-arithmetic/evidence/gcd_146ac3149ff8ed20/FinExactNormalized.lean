import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat} {_x1 : Fin (Nat.succ _x0)}, ((_x1.val < _x0) ↔ (¬ (_x1 = (⟨_x0, (Nat.lt_succ_of_le (Nat.le_refl _x0))⟩ : Fin (Nat.succ _x0))))) := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val ( x1.isLt )
  exact (Iff.intro (fun h0 => (fun h1 => ( ( certificate ).mp ( h0 ) ) (by have fin_value_equality := congrArg Fin.val ( h1 ); exact fin_value_equality))) (fun h0 => ( ( certificate ).mpr (fun h1 => ( h0 ) (Fin.eq_of_val_eq ( h1 ))) )))

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
