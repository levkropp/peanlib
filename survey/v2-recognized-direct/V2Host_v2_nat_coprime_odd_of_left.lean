import RootFactorSupport
import V2Proof_v2_nat_coprime_odd_of_left
import Mathlib.Data.Nat.Prime.Basic

namespace V2Proof_v2_nat_coprime_odd_of_left
open RootExtract.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem equivalent :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False))) ↔
    (∀ a0 : Nat, ((Nat.Coprime 2 a0) → (oddNat a0))) :=
  (forall_congr' (fun a0 : Nat => (imp_congr (nCoprimeIff 2 a0) (nOddIff a0))))
theorem original : (∀ a0 : Nat, ((Nat.Coprime 2 a0) → (oddNat a0))) := equivalent.mp exportedNegative
end V2Proof_v2_nat_coprime_odd_of_left
#print axioms V2Proof_v2_nat_coprime_odd_of_left.original
