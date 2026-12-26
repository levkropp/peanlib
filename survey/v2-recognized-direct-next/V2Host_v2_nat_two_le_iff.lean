import RootFactorSupport
import V2Proof_v2_nat_two_le_iff
import Mathlib.Data.Nat.Init

namespace V2Proof_v2_nat_two_le_iff
open RootExtract.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem equivalent :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → False)) → False)) → ((((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False)) → False)) → False)) ↔
    (∀ a0 : Nat, ((2 ≤ a0) ↔ ((¬ (a0 = 0)) ∧ (¬ (a0 = 1))))) :=
  (forall_congr' (fun a0 : Nat => (nBiIff (nleIff 2 a0) (nAndIff (imp_congr Iff.rfl Iff.rfl) (imp_congr Iff.rfl Iff.rfl)))))
theorem original : (∀ a0 : Nat, ((2 ≤ a0) ↔ ((¬ (a0 = 0)) ∧ (¬ (a0 = 1))))) := equivalent.mp exportedNegative
end V2Proof_v2_nat_two_le_iff
#print axioms V2Proof_v2_nat_two_le_iff.original
