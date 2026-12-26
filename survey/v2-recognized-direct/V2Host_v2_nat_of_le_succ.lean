import RootFactorSupport
import V2Proof_v2_nat_of_le_succ
import Mathlib.Data.Nat.Init

namespace V2Proof_v2_nat_of_le_succ
open RootExtract.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem equivalent :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False) → ((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → False) → (n0 = (Nat.succ n1)))))) ↔
    (∀ a0 : Nat, (∀ a1 : Nat, ((a0 ≤ (Nat.succ a1)) → ((a0 ≤ a1) ∨ (a0 = (Nat.succ a1)))))) :=
  (forall_congr' (fun a0 : Nat => (forall_congr' (fun a1 : Nat => (imp_congr (nleIff a0 (Nat.succ a1)) (nOrIff (nleIff a0 a1) Iff.rfl))))))
theorem original : (∀ a0 : Nat, (∀ a1 : Nat, ((a0 ≤ (Nat.succ a1)) → ((a0 ≤ a1) ∨ (a0 = (Nat.succ a1)))))) := equivalent.mp exportedNegative
end V2Proof_v2_nat_of_le_succ
#print axioms V2Proof_v2_nat_of_le_succ.original
