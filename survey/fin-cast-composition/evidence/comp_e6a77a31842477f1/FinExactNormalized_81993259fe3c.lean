import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_81993259fe3c : ∀ {n : Nat} {a : Fin (n+2)} {b : Fin (n+1)} (ha : a ≠ Fin.last (n+1)) (hb : b ≠ Fin.last n) (hk : (a.succAbove b) ≠ Fin.last (n+1)), ((⟨a.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun e => ha (Fin.eq_of_val_eq e))⟩ : Fin (n+1)).succAbove (⟨b.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (fun e => hb (Fin.eq_of_val_eq e))⟩ : Fin n)) = (⟨(a.succAbove b).val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (a.succAbove b).isLt) (fun e => hk (Fin.eq_of_val_eq e))⟩ : Fin (n+1)) := by
  intro n a b ha hb hk
  have certificate := Replay.arithmetic a.val b.val (a.succAbove b).val ((⟨a.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun e => ha (Fin.eq_of_val_eq e))⟩ : Fin (n+1)).succAbove (⟨b.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (fun e => hb (Fin.eq_of_val_eq e))⟩ : Fin n)).val (Peanlib.FinAboveSupport.aboveGraph a b) (Peanlib.FinAboveSupport.aboveGraph (⟨a.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun e => ha (Fin.eq_of_val_eq e))⟩ : Fin (n+1)) (⟨b.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (fun e => hb (Fin.eq_of_val_eq e))⟩ : Fin n))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_81993259fe3c
