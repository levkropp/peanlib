-- Signed-power certificate-backed host proof; independently stock-checked.
import PowerCastPort
import GraphHost
namespace Peanlib.CloudSignedPower
open Peanlib.CloudNatCastMapPrime Peanlib.CloudIntCastArithmetic Peanlib.Compare
universe u
set_option linter.unusedSectionVars false
theorem splitRemainder (m a b r s : Nat) (hr : r<m) (hs : s<m)
    (e : m*a+r=m*b+s) : r=s := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _ hsplit
  apply hsplit m a b r s ((nltIff _ _).mpr hr) ((nltIff _ _).mpr hs)
  intro forward _
  exact forward e (fun _ hrs=>deny hrs)
theorem parityNextCF (k : Nat) :
    (k%2=0 ∧ k.succ%2=1) ∨ (k%2=1 ∧ k.succ%2=0) := by
  have L:=Nat.mod_lt k (Nat.succ_pos 1)
  have E:=splitNat (Nat.succ_pos 1) k
  cases F:k%2 with
  | zero =>
    left
    refine ⟨rfl,?_⟩
    rw [F,Nat.add_zero] at E
    have T:2*(k.succ/2)+k.succ%2=2*(k/2)+1:=(splitNat (Nat.succ_pos 1) k.succ).trans (congrArg Nat.succ E.symm)
    exact splitRemainder 2 (k.succ/2) (k/2) (k.succ%2) 1 (Nat.mod_lt _ (Nat.succ_pos 1)) (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) T
  | succ r =>
    cases r with
    | zero =>
      right
      refine ⟨rfl,?_⟩
      rw [F] at E
      have T:2*(k.succ/2)+k.succ%2=2*(k/2).succ+0:=(splitNat (Nat.succ_pos 1) k.succ).trans ((congrArg Nat.succ E.symm).trans (by rw [Nat.mul_succ,Nat.add_zero]))
      exact splitRemainder 2 (k.succ/2) (k/2).succ (k.succ%2) 0 (Nat.mod_lt _ (Nat.succ_pos 1)) (Nat.succ_pos 1) T
    | succ r =>
      rw [F] at L
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) L)
theorem negNatMulNegSuccCF (a b : Nat) : Int.negOfNat a * Int.negSucc b=Int.ofNat (a*b.succ) := by
  cases a with
  | zero =>
    change Int.negOfNat (0*b.succ)=Int.ofNat (0*b.succ)
    rw [Nat.zero_mul];rfl
  | succ a => rfl
theorem intPowZeroCF (a : Int) : Int.pow a 0=Int.ofNat 1 := by cases a <;> rfl
theorem intPowSuccCF (a : Int) (k : Nat) : Int.pow a k.succ=Int.pow a k*a := by
  cases a with
  | ofNat a => rfl
  | negSucc a =>
    change (if k.succ%2=0 then Int.ofNat (Nat.pow a.succ k.succ) else Int.negOfNat (Nat.pow a.succ k.succ))=(if k%2=0 then Int.ofNat (Nat.pow a.succ k) else Int.negOfNat (Nat.pow a.succ k))*Int.negSucc a
    cases parityNextCF k with
    | inl e =>
      have H:k.succ%2≠0:=fun h=>Nat.noConfusion (e.2.symm.trans h)
      rw [if_pos e.1,if_neg H]
      rfl
    | inr e =>
      have H:k%2≠0:=fun h=>Nat.noConfusion (e.1.symm.trans h)
      rw [if_neg H,if_pos e.2,negNatMulNegSuccCF]
      rfl
theorem castIntNPower (R : Type u) [NonAssocRing R] [Pow R Nat] [NatPowAssoc R]
    (n : Int) : ∀ m : Nat, ((Int.pow n m : Int) : R)=(n:R)^m := by
  intro m
  refine propagate (fun k=>((Int.pow n k : Int):R)=(n:R)^k) ?_ ?_ m
  · rw [intPowZeroCF,ofNatCF,Nat.cast_one,NatPowAssoc.npow_zero]
  · intro k h
    rw [intPowSuccCF,iMul,h]
    exact ((NatPowAssoc.npow_add k 1 (n:R)).trans (congrArg (fun z => (n:R)^k*z) (NatPowAssoc.npow_one (n:R)))).symm
theorem castIntPower {R : Type u} [Ring R] (n : Int) (m : Nat) :
    ((Int.pow n m : Int) : R)=(n:R)^m := by
  refine propagate (fun k=>((Int.pow n k : Int):R)=(n:R)^k) ?_ ?_ m
  · rw [intPowZeroCF,ofNatCF,Nat.cast_one,pow_zero]
  · intro k h
    rw [intPowSuccCF,iMul,h,pow_succ]
private theorem natMulCast {R : Type u} [NonAssocSemiring R] (n m : Nat) :
    ((n*m : Nat) : R) = (n:R)*m := by
  refine propagate (fun k=>((n*k : Nat):R)=(n:R)*k) ?_ ?_ m
  · rw [Nat.mul_zero,Nat.cast_zero,mul_zero]
  · intro k h;rw [Nat.mul_succ,nAdd,h,Nat.cast_succ,mul_add,mul_one]
theorem castNatPower {R : Type u} [Semiring R] (n : Nat) : ∀ m : Nat,
    ((Nat.pow n m : Nat) : R)=(n:R)^m := by
  intro m
  refine propagate (fun k=>((Nat.pow n k : Nat):R)=(n:R)^k) ?_ ?_ m
  · change ((1 : Nat):R)=(n:R)^0
    rw [Nat.cast_one,pow_zero]
  · intro k h
    change ((Nat.pow n k * n : Nat):R)=(n:R)^k.succ
    rw [natMulCast,h,pow_succ]
end Peanlib.CloudSignedPower
#print axioms Peanlib.CloudSignedPower.splitRemainder
#print axioms Peanlib.CloudSignedPower.parityNextCF
#print axioms Peanlib.CloudSignedPower.intPowSuccCF
#print axioms Peanlib.CloudSignedPower.castIntNPower
#print axioms Peanlib.CloudSignedPower.castIntPower
#print axioms Peanlib.CloudSignedPower.castNatPower
