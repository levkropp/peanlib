import RootFactorSupport
import V2Proof_v2_nat_prime_dvd_or_dvd
import Mathlib.Data.Nat.Prime.Defs

namespace V2Proof_v2_nat_prime_dvd_or_dvd
open RootExtract.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem equivalent :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))))))) ↔
    (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, ((primeNat a0) → ((a0 ∣ (a1 * a2)) → ((a0 ∣ a1) ∨ (a0 ∣ a2))))))) :=
  (forall_congr' (fun a0 : Nat => (forall_congr' (fun a1 : Nat => (forall_congr' (fun a2 : Nat => (imp_congr (nPrimeIff a0) (imp_congr (nDvdIff a0 (a1 * a2)) (nOrIff (nDvdIff a0 a1) (nDvdIff a0 a2))))))))))
theorem original : (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, ((primeNat a0) → ((a0 ∣ (a1 * a2)) → ((a0 ∣ a1) ∨ (a0 ∣ a2))))))) := equivalent.mp exportedNegative
theorem clean : ∀ (p a b:Nat), RootExtract.MathlibView.prime p → p ∣ a*b → p∣a∨p∣b := by
  intro p a b h;exact original p a b ((RootExtract.MathlibView.primeIff p).mpr h)
end V2Proof_v2_nat_prime_dvd_or_dvd
#print axioms V2Proof_v2_nat_prime_dvd_or_dvd.clean
