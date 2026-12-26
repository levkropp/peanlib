import RootFactorSupport
import V2Proof_v2_nat_two_not_dvd_two_mul_sub_one
import Mathlib.Algebra.Group.Nat.Even

namespace V2Proof_v2_nat_two_not_dvd_two_mul_sub_one
open RootExtract.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem equivalent :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((Nat.succ 0) + n1) = ((Nat.succ (Nat.succ 0)) * n0))) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n1) → False)) → False))) → False))) ↔
    (∀ a0 : Nat, ((0 < a0) → (¬ (2 ∣ ((2 * a0) - 1))))) :=
  (forall_congr' (fun a0 : Nat => (imp_congr (nltIff 0 a0) (imp_congr (by
    constructor
    · intro source
      exact (nDvdIff 2 ((2 * a0) - 1)).mp (source ((2 * a0) - 1) ((nsubIff (2 * a0) 1 ((2 * a0) - 1)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nsubIff (2 * a0) 1 g0).mp hg0
      subst g0
      exact (nDvdIff 2 ((2 * a0) - 1)).mpr source) Iff.rfl))))
theorem original : (∀ a0 : Nat, ((0 < a0) → (¬ (2 ∣ ((2 * a0) - 1))))) := equivalent.mp exportedNegative
end V2Proof_v2_nat_two_not_dvd_two_mul_sub_one
#print axioms V2Proof_v2_nat_two_not_dvd_two_mul_sub_one.original
