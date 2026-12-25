import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8faece8e4312 : ∀ {n : Nat} {i : Fin (n+1)} (h : i ≠ (⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ _)⟩ : Fin (n+1))) (h2 : i.rev ≠ Fin.last n), ((Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))).rev = (⟨i.rev.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.rev.isLt) (fun e => h2 (Fin.eq_of_val_eq e))⟩ : Fin n) := by
  intro n i h h2
  have certificate := Replay.arithmetic n i.val i.rev.val (Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).val ((Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))).rev.val ((Peanlib.SubgraphSupport.subGraph (n+1) (Nat.succ i.val)).1 i.isLt) (Peanlib.FinAboveSupport.predCleanGraph i (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) ((Peanlib.SubgraphSupport.subGraph n (Nat.succ (Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).val)).1 (Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).isLt)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_8faece8e4312
