import RootFactorSupport
import V2Proof_v2_nat_succ_mod_two_eq_zero_iff
import Mathlib.Algebra.Group.Nat.Even

namespace V2Proof_v2_nat_succ_mod_two_eq_zero_iff
open RootExtract.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem equivalent :
    (∀ n0 : Nat, ((((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0))) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → False)) → False)) ↔
    (∀ a0 : Nat, ((((a0 + 1) % 2) = 0) ↔ ((a0 % 2) = 1))) :=
  (forall_congr' (fun a0 : Nat => (nBiIff (by
    constructor
    · intro source
      exact Iff.rfl.mp (source ((a0 + 1) % 2) ((nmodIff (a0 + 1) 2 ((a0 + 1) % 2)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nmodIff (a0 + 1) 2 g0).mp hg0
      subst g0
      exact Iff.rfl.mpr source) (by
    constructor
    · intro source
      exact Iff.rfl.mp (source (a0 % 2) ((nmodIff a0 2 (a0 % 2)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nmodIff a0 2 g0).mp hg0
      subst g0
      exact Iff.rfl.mpr source))))
theorem original : (∀ a0 : Nat, ((((a0 + 1) % 2) = 0) ↔ ((a0 % 2) = 1))) := equivalent.mp exportedNegative
end V2Proof_v2_nat_succ_mod_two_eq_zero_iff
#print axioms V2Proof_v2_nat_succ_mod_two_eq_zero_iff.original
