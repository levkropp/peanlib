import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e30d97c78a37 : ∀ {n m : Nat} (i : Fin n), (Fin.castAdd m i).succ = if h : i.succ=Fin.last n then (⟨n+0%(m+1),Nat.add_lt_add_left (Nat.mod_lt 0 (Nat.zero_lt_succ m)) n⟩ : Fin (n+m+1)) else (⟨i.val+1,Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) (fun e => h (Fin.eq_of_val_eq e))) (Nat.le_add_right n (m+1))⟩ : Fin (n+m+1)) := by
  intro n m i
  have certificate := Replay.arithmetic n i.val (0%(m+1)) (Nat.zero_mod (m+1))
  exact by
    split
    · rename_i h; exact Fin.eq_of_val_eq (certificate.1 (congrArg Fin.val h))
    · rename_i h; exact Fin.eq_of_val_eq (certificate.2 (fun e => h (Fin.eq_of_val_eq e)))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_e30d97c78a37
