import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_ad3d5af970e8 : ∀ {n : Nat} {u v0 : Fin (n+2)}, u.val<v0.val → ((n+2-((u.val+(1%(n+2)))%(n+2))+v0.val)%(n+2)) < ((n+2-u.val+v0.val)%(n+2)) := by
  intro n u v0 h
  have certificate := Replay.arithmetic (n+2) u.val v0.val ((u.val+(1%(n+2)))%(n+2)) (n+2-u.val) (n+2-((u.val+(1%(n+2)))%(n+2))) (v0.val-u.val) (v0.val-((u.val+(1%(n+2)))%(n+2))) ((n+2-u.val+v0.val)%(n+2)) ((n+2-((u.val+(1%(n+2)))%(n+2))+v0.val)%(n+2)) h v0.isLt (by rw [(Peanlib.Compare.splitUnique (Nat.mod_lt 1 (Nat.zero_lt_succ (n+1))) (Nat.succ_lt_succ (Nat.zero_lt_succ n)) ((Peanlib.SubgraphSupport.splitNat (Nat.zero_lt_succ (n+1)) 1).trans ((Nat.zero_add 1).symm.trans (congrArg (·+1) (Nat.mul_zero (n+2)).symm)))).2]; exact Peanlib.SubgraphSupport.modGraph (u.val+1) (n+2)) ((Peanlib.SubgraphSupport.subGraph (n+2) u.val).1 (Nat.le_of_lt u.isLt)) ((Peanlib.SubgraphSupport.subGraph (n+2) ((u.val+(1%(n+2)))%(n+2))).1 (Nat.le_of_lt (Nat.mod_lt _ (Nat.zero_lt_succ (n+1))))) ((Peanlib.SubgraphSupport.subGraph v0.val u.val).1 (Nat.le_of_lt h)) (Peanlib.SubgraphSupport.subGraph v0.val ((u.val+(1%(n+2)))%(n+2))) (Peanlib.SubgraphSupport.modGraph (n+2-u.val+v0.val) (n+2)) (Peanlib.SubgraphSupport.modGraph (n+2-((u.val+(1%(n+2)))%(n+2))+v0.val) (n+2))
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_ad3d5af970e8
