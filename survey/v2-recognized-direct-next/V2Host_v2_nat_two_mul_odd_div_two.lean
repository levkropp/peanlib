import RootFactorSupport
import V2Proof_v2_nat_two_mul_odd_div_two
import Mathlib.Data.Nat.Init

namespace V2Proof_v2_nat_two_mul_odd_div_two
open RootExtract.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem equivalent :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n1) = n2))))))) ↔
    (∀ a0 : Nat, (((a0 % 2) = 1) → ((2 * (a0 / 2)) = (a0 - 1)))) :=
  (forall_congr' (fun a0 : Nat => (imp_congr (by
    constructor
    · intro source
      exact Iff.rfl.mp (source (a0 % 2) ((nmodIff a0 2 (a0 % 2)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nmodIff a0 2 g0).mp hg0
      subst g0
      exact Iff.rfl.mpr source) (by
    constructor
    · intro source
      exact Iff.rfl.mp (source (a0 / 2) (a0 - 1) ((ndivIff a0 2 (a0 / 2)).mpr rfl) ((nsubIff a0 1 (a0 - 1)).mpr rfl))
    · intro source g0 g1 hg0 hg1
      have eg0 := (ndivIff a0 2 g0).mp hg0
      have eg1 := (nsubIff a0 1 g1).mp hg1
      subst g0
      subst g1
      exact Iff.rfl.mpr source))))
theorem original : (∀ a0 : Nat, (((a0 % 2) = 1) → ((2 * (a0 / 2)) = (a0 - 1)))) := equivalent.mp exportedNegative
end V2Proof_v2_nat_two_mul_odd_div_two
#print axioms V2Proof_v2_nat_two_mul_odd_div_two.original
