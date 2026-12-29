import Arithmetic
import GraphHost
import Mathlib.Data.Nat.ModEq

namespace Peanlib.NatModCast
open Peanlib.Compare
universe u
set_option linter.unusedVariables false
set_option maxHeartbeats 10000000
abbrev R (a m r : Nat) := (m=0 → r=a) ∧ (0<m → r<m ∧ ∃ q:Nat,m*q+r=a)
abbrev Q (a m q : Nat) := (m=0 → q=0) ∧ (0<m → ∃ r:Nat,r<m ∧ m*q+r=a)

theorem remWitness (a m : Nat) : R a m (a%m) := by
  refine ⟨?_,fun hp=>⟨Nat.mod_lt a hp,a/m,splitNat hp a⟩⟩
  intro h; subst m; exact modZero a

theorem quotWitness (a m : Nat) : Q a m (a/m) := by
  refine ⟨?_,fun hp=>⟨a%m,Nat.mod_lt a hp,splitNat hp a⟩⟩
  intro h; subst m; exact byZero a

theorem balances (m a b : Nat) :
    (a%m=b%m → a+m*(b/m)=b+m*(a/m)) ∧
    (∀ u v : Nat, a+m*u=b+m*v → a%m=b%m) :=
  Replay.arithmetic m a b (a%m) (b%m) (a/m) (b/m)
    (remWitness a m) (remWitness b m) (quotWitness a m) (quotWitness b m)

section Cast
variable {M : Type u} [AddCommMonoidWithOne M]

theorem castAdd (a b : Nat) : ((a+b : Nat) : M) = (a:M)+(b:M) := by
  induction b with
  | zero => rw [Nat.add_zero,Nat.cast_zero,add_zero]
  | succ b ih => rw [Nat.add_succ,Nat.cast_succ,ih,Nat.cast_succ,add_assoc]

theorem castMulSmul (n k : Nat) : ((n*k : Nat):M) = k • (n:M) := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.cast_zero,zero_nsmul]
  | succ k ih => rw [Nat.mul_succ,castAdd,ih,succ_nsmul]

theorem castBalance (a n k : Nat) : ((a+n*k : Nat):M) = k • (n:M)+(a:M) := by
  rw [castAdd,castMulSmul,add_comm]

-- The witnesses are the two concrete quotient values from the actual PA
-- balanced-remainder theorem. No specialization of the carrier is made.
theorem natCast {a b n : Nat} (h : a%n=b%n) :
    ∃ k l : Nat, k • (n:M)+(a:M)=l • (n:M)+(b:M) := by
  refine ⟨b/n,a/n,?_⟩
  rw [← castBalance a n (b/n),← castBalance b n (a/n)]
  exact congrArg (fun k : Nat => (k:M)) ((balances n a b).1 h)

theorem natCastIff [CharZero M] {a b n : Nat} :
    (∃ k l : Nat, k • (n:M)+(a:M)=l • (n:M)+(b:M)) ↔ a%n=b%n := by
  constructor
  · intro h
    obtain ⟨k,l,e⟩ := h
    rw [← castBalance a n k,← castBalance b n l] at e
    exact (balances n a b).2 k l (Nat.cast_injective e)
  · exact natCast
end Cast
end Peanlib.NatModCast
#print axioms Peanlib.NatModCast.balances
#print axioms Peanlib.NatModCast.natCast
#print axioms Peanlib.NatModCast.natCastIff
