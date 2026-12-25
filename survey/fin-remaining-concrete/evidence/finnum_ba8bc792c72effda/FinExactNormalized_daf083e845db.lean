import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_daf083e845db : ∀ {n : Nat} [inst : NeZero n], (⟨1%(n+2),((Peanlib.Compare.splitUnique (Nat.mod_lt 1 (Nat.zero_lt_succ (n+1))) (Nat.succ_lt_succ (Nat.zero_lt_succ n)) ((Peanlib.SubgraphSupport.splitNat (Nat.zero_lt_succ (n+1)) 1).trans ((Nat.zero_add 1).symm.trans (congrArg (·+1) (Nat.mul_zero (n+2)).symm)))).2).symm ▸ (Nat.succ_lt_succ (Nat.pos_of_ne_zero inst.out))⟩ : Fin (n+1)) = (⟨1%(n+1),Nat.mod_lt 1 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) := by
  intro n inst
  have certificate := Replay.arithmetic 
  exact Fin.eq_of_val_eq ((certificate (n+2) 1 (1%(n+2)) (Nat.succ_lt_succ (Nat.zero_lt_succ n)) (Peanlib.SubgraphSupport.modGraph 1 (n+2))).trans (certificate (n+1) 1 (1%(n+1)) (Nat.succ_lt_succ (Nat.pos_of_ne_zero inst.out)) (Peanlib.SubgraphSupport.modGraph 1 (n+1))).symm)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_daf083e845db
