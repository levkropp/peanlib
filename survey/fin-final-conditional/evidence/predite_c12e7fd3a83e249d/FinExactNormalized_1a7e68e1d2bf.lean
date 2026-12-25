import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_1a7e68e1d2bf : ∀ {n : Nat} [inst : NeZero n] {i : Fin (n+1)}, (Peanlib.FinAboveSupport.predAboveClean (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) i) = if h : i=(⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) then (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) else (Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) := by
  intro n inst i
  have certificate := Replay.arithmetic (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val i.val (Peanlib.FinAboveSupport.predAboveClean (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) i).val (Peanlib.FinAboveSupport.predAboveGraph (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) i) (Nat.zero_mod n)
  exact by
    split
    · rename_i h; exact Fin.eq_of_val_eq ((certificate.1 ((congrArg Fin.val h).trans (Nat.zero_mod (n+1)))).trans (Nat.zero_mod n).symm)
    · rename_i h; exact Fin.eq_of_val_eq (Nat.succ.inj ((certificate.2 (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod (n+1)).symm)))).trans ((Peanlib.FinAboveSupport.predCleanGraph i (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))).symm))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_1a7e68e1d2bf
