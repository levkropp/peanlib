import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5a78df4cf2ff : ∀ {n : Nat} {a : Fin (n+1)} (h : a ≠ Fin.last n) (h2 : a.succ ≠ Fin.last (n+1)), (⟨a.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun e => h (Fin.eq_of_val_eq e))⟩ : Fin n).succ = (⟨a.succ.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.succ.isLt) (fun e => h2 (Fin.eq_of_val_eq e))⟩ : Fin (n+1)) := by
  intro n a h h2
  have certificate := Replay.arithmetic (a.val+1)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_5a78df4cf2ff
