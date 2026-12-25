import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_23c963efd876 : ∀ {n : Nat} {i : Fin (n+1)} (h : i ≠ Fin.last n) (h2 : i.rev ≠ (⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ _)⟩ : Fin (n+1))), ((⟨i.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => h (Fin.eq_of_val_eq e))⟩ : Fin n)).rev = (Peanlib.FinAboveSupport.predClean i.rev (Nat.pos_of_ne_zero (fun e => h2 (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) := by
  intro n i h h2
  have certificate := Replay.arithmetic n i.val i.rev.val ((⟨i.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => h (Fin.eq_of_val_eq e))⟩ : Fin n)).rev.val (Peanlib.FinAboveSupport.predClean i.rev (Nat.pos_of_ne_zero (fun e => h2 (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).val ((Peanlib.SubgraphSupport.subGraph (n+1) (Nat.succ i.val)).1 i.isLt) ((Peanlib.SubgraphSupport.subGraph n (Nat.succ (⟨i.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => h (Fin.eq_of_val_eq e))⟩ : Fin n).val)).1 (⟨i.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => h (Fin.eq_of_val_eq e))⟩ : Fin n).isLt) (Peanlib.FinAboveSupport.predCleanGraph i.rev (Nat.pos_of_ne_zero (fun e => h2 (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_23c963efd876
