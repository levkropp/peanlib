import RootFactorSupport
import V2Proof_v2_nat_modeq_of_dvd_prime
import Mathlib.Data.Nat.ModEq

namespace V2Proof_v2_nat_modeq_of_dvd_prime
open RootExtract.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem equivalent :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → ((n1 + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)))))) ↔
    (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, ((a1 ≤ a2) → ((a0 ∣ (a2 - a1)) → (sameMod a0 a1 a2)))))) :=
  (forall_congr' (fun a0 : Nat => (forall_congr' (fun a1 : Nat => (forall_congr' (fun a2 : Nat => (imp_congr (nleIff a1 a2) (imp_congr (by
    constructor
    · intro source
      exact (nDvdIff a0 (a2 - a1)).mp (source (a2 - a1) ((nsubIff a2 a1 (a2 - a1)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nsubIff a2 a1 g0).mp hg0
      subst g0
      exact (nDvdIff a0 (a2 - a1)).mpr source) (nModEqIff a0 a1 a2)))))))))
theorem original : (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, ((a1 ≤ a2) → ((a0 ∣ (a2 - a1)) → (sameMod a0 a1 a2)))))) := equivalent.mp exportedNegative
end V2Proof_v2_nat_modeq_of_dvd_prime
#print axioms V2Proof_v2_nat_modeq_of_dvd_prime.original
