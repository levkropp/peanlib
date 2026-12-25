import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_04dfc24df5d1 : ∀ {n : Nat} [inst : NeZero n], ∀ (h : (⟨1%(n+1),Nat.mod_lt 1 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) ≠ (⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1))), (Peanlib.FinAboveSupport.predClean (⟨1%(n+1),Nat.mod_lt 1 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) = (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) := by
  intro n inst h
  have certificate := Replay.arithmetic 
  exact Fin.eq_of_val_eq ((Nat.succ.inj ((Peanlib.FinAboveSupport.predCleanGraph (⟨1%(n+1),Nat.mod_lt 1 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).trans (certificate (n+1) 1 (1%(n+1)) (Nat.succ_lt_succ (Nat.pos_of_ne_zero inst.out)) (Peanlib.SubgraphSupport.modGraph 1 (n+1))))).trans (Nat.zero_mod n).symm)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_04dfc24df5d1
