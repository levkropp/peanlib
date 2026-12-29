import MonotoneResidual
import Mathlib.Algebra.Order.Group.Basic

namespace Peanlib.CloudOrderedZPow
open Peanlib.MonotoneGap Peanlib.MonotoneResidual Peanlib.IntOrderElim Peanlib.IntArchimedean
open Peanlib.CheckedQuad.Difference
universe u
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

private theorem signedEqFromPair (m n : Int)
    (h : (reprPair m).1 + (reprPair n).2 = (reprPair m).2 + (reprPair n).1) : m=n := by
  have e := (Peanlib.CheckedQuad.Difference.eq (reprPair m).1 (reprPair m).2
    (reprPair n).1 (reprPair n).2).mpr h
  rw [reprEq,reprEq] at e
  exact e

private theorem signedLtFromPair (m n : Int)
    (h : (reprPair m).1 + (reprPair n).2 < (reprPair m).2 + (reprPair n).1) : Int.lt m n := by
  apply (preorderCF.lt_iff_le_not_ge m n).mpr
  refine ⟨(intPairLE m n).mpr (Nat.le_of_lt h), ?_⟩
  intro h'
  have e := (intPairLE n m).mp h'
  rw [Nat.add_comm (reprPair n).1 (reprPair m).2,
      Nat.add_comm (reprPair n).2 (reprPair m).1] at e
  exact Nat.not_le_of_gt h e

private theorem signedTri (m n : Int) : m<n ∨ m=n ∨ n<m := by
  let l := (reprPair m).1+(reprPair n).2
  let r := (reprPair m).2+(reprPair n).1
  cases Nat.le_total l r with
  | inl h =>
    cases Nat.eq_or_lt_of_le h with
    | inl e => exact .inr (.inl (signedEqFromPair m n e))
    | inr e => exact .inl (signedLtFromPair m n e)
  | inr h =>
    cases Nat.eq_or_lt_of_le h with
    | inl e => exact .inr (.inl (signedEqFromPair m n e.symm))
    | inr e =>
      apply Or.inr
      apply Or.inr
      apply signedLtFromPair n m
      rw [Nat.add_comm (reprPair n).1 (reprPair m).2,
          Nat.add_comm (reprPair n).2 (reprPair m).1]
      exact e

section OrderedGroup
variable {G : Type u} [grp : CommGroup G] [ord : PartialOrder G] [IsOrderedMonoid G]
local instance cleanGroup : Group G := grp.toGroup
local instance cleanDivInv : DivInvMonoid G := grp.toGroup.toDivInvMonoid
local instance cleanMonoid : Monoid G := grp.toGroup.toDivInvMonoid.toMonoid
local instance cleanMulOne : MulOneClass G := grp.toGroup.toDivInvMonoid.toMonoid.toMulOneClass
local instance cleanOne : One G := grp.toGroup.toDivInvMonoid.toMonoid.toMulOneClass.toOne
local instance cleanMul : Mul G := grp.toGroup.toDivInvMonoid.toMonoid.toMulOneClass.toMul
local instance cleanInv : Inv G := grp.toGroup.toDivInvMonoid.toInv
local instance cleanPowInt : Pow G Int := @ZPow.toPow G grp.toGroup.toDivInvMonoid.toZPow
local instance cleanPowNat : Pow G Nat := @NPow.toPow G grp.toGroup.toDivInvMonoid.toMonoid.toNPow

private theorem mulWeak {a b : G} (h : a≤b) (c : G) : a*c≤b*c :=
  IsOrderedMonoid.mul_le_mul_left a b h c
private theorem mulStrict {a b : G} (h : a<b) (c : G) : a*c<b*c := by
  apply lt_of_le_of_ne (mulWeak (le_of_lt h) c)
  intro e
  apply ne_of_lt h
  have e' := congrArg (fun x => x*c⁻¹) e
  rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one,mul_one] at e'
  exact e' 
private theorem mulWeakLeft {a b : G} (h : a≤b) (c : G) : c*a≤c*b := by
  rw [mul_comm c a,mul_comm c b]
  exact mulWeak h c
private theorem mulStrictLeft {a b : G} (h : a<b) (c : G) : c*a<c*b := by
  rw [mul_comm c a,mul_comm c b]
  exact mulStrict h c

private theorem signedSucc (a : G) (n : Int) : a^(n+1) = a^n*a := by
  cases n with
  | ofNat k =>
    change a^(Int.ofNat k.succ) = a^(Int.ofNat k)*a
    exact DivInvMonoid.zpow_succ' k a
  | negSucc k =>
    cases k with
    | zero =>
      change a^(0:Int) = a^(Int.negSucc 0)*a
      rw [zpow_zero,zpow_negSucc,pow_one,inv_mul_cancel]
    | succ k =>
      change a^(Int.negSucc k) = a^(Int.negSucc k.succ)*a
      rw [zpow_negSucc,zpow_negSucc,pow_succ a (k+1),mul_inv_rev,mul_comm a⁻¹, mul_assoc,inv_mul_cancel,mul_one]

variable {m n : Int} {a b : G}

theorem expStrict {G : Type u} [grp : CommGroup G] [ord : PartialOrder G] [IsOrderedMonoid G] {a : G} (ha : 1<a) :
    @StrictMono Int G preorderCF ‹PartialOrder G›.toPreorder (fun n => a^n) := by
  intro i j h
  apply intRelLT (·<·) (fun h₁ h₂=>lt_trans h₁ h₂) _ h
  intro k
  rw [signedSucc]
  have e := mulStrictLeft ha (a^k)
  rw [mul_one] at e
  exact e

theorem expAnti {G : Type u} [grp : CommGroup G] [ord : PartialOrder G] [IsOrderedMonoid G] {a : G} (ha : a<1) :
    @StrictAnti Int G preorderCF ‹PartialOrder G›.toPreorder (fun n => a^n) := by
  intro i j h
  apply intRelLT (·>·) (fun h₁ h₂=>lt_trans h₂ h₁) _ h
  intro k
  rw [signedSucc]
  have e := mulStrictLeft ha (a^k)
  rw [mul_one] at e
  exact e

theorem expMono {G : Type u} [grp : CommGroup G] [ord : PartialOrder G] [IsOrderedMonoid G] {a : G} (ha : 1≤a) :
    @Monotone Int G preorderCF ‹PartialOrder G›.toPreorder (fun n => a^n) := by
  intro i j h
  apply intRelLE (·≤·) (fun _=>le_rfl) (fun h₁ h₂=>le_trans h₁ h₂) _ h
  intro k
  rw [signedSucc]
  have e := mulWeakLeft ha (a^k)
  rw [mul_one] at e
  exact e

theorem expLE {G : Type u} [grp : CommGroup G] [ord : PartialOrder G] [IsOrderedMonoid G] {m n : Int} {a : G} (ha : 1≤a) (h : m≤n) : a^m≤a^n := expMono ha h
theorem expLT {G : Type u} [grp : CommGroup G] [ord : PartialOrder G] [IsOrderedMonoid G] {m n : Int} {a : G} (ha : 1<a) (h : m<n) : a^m<a^n := expStrict ha h

theorem expEqIff {G : Type u} [grp : CommGroup G] [ord : PartialOrder G] [IsOrderedMonoid G] {a : G} (ha : 1<a) {m n : Int} : a^m=a^n ↔ m=n := by
  constructor
  · intro e
    cases signedTri m n with
    | inl h => exact False.elim ((ne_of_lt (expLT ha h)) e)
    | inr h =>
      cases h with
      | inl e => exact e
      | inr h => exact False.elim ((ne_of_lt (expLT ha h)) e.symm)
  · intro e
    exact congrArg (fun k:Int=>a^k) e

theorem expLeIff {G : Type u} [grp : CommGroup G] [ord : PartialOrder G] [IsOrderedMonoid G] {m n : Int} {a : G} (ha : 1<a) : a^m≤a^n ↔ m≤n := by
  constructor
  · intro h
    cases signedTri m n with
    | inl h => exact (preorderCF.lt_iff_le_not_ge m n).mp h |>.1
    | inr h' =>
      cases h' with
      | inl e => exact e ▸ preorderCF.le_refl m
      | inr h' => exact False.elim (not_le_of_gt (expLT ha h') h)
  · exact expLE (le_of_lt ha)

theorem expLtIff {G : Type u} [grp : CommGroup G] [ord : PartialOrder G] [IsOrderedMonoid G] {m n : Int} {a : G} (ha : 1<a) : a^m<a^n ↔ m<n := by
  constructor
  · intro h
    cases signedTri m n with
    | inl h => exact h
    | inr h' =>
      cases h' with
      | inl e => exact False.elim (lt_irrefl _ (e ▸ h))
      | inr h' => exact False.elim (not_le_of_gt h (le_of_lt (expLT ha h')))
  · exact expLT ha

private theorem natBaseLE (h : a≤b) (k : Nat) : a^k≤b^k := by
  induction k with
  | zero =>
    calc
      a^0 = 1 := pow_zero a
      _ ≤ 1 := le_rfl
      _ = b^0 := (pow_zero b).symm
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact le_trans (mulWeakLeft h (a^k)) (mulWeak ih b)

private theorem natBaseLT (h : a<b) (k : Nat) : a^k.succ<b^k.succ := by
  induction k with
  | zero => rw [pow_one,pow_one]; exact h
  | succ k ih =>
    rw [pow_succ a k.succ,pow_succ b k.succ]
    exact lt_trans (mulStrictLeft h (a^k.succ)) (mulStrict ih b)

private theorem zeroPlusCast (k : Nat) : Int.add 0 (Int.ofNat k) = Int.ofNat k := by
  change (0:Int)+Int.ofNat k=Int.ofNat k
  rw [addNatCF]
  change value (0+k) 0=Int.ofNat k
  rw [Nat.zero_add,pos]

theorem baseLE (hn : 0≤n) (h : a≤b) : a^n≤b^n := by
  apply exactLE hn
  intro k e
  have e' := (zeroPlusCast k).symm.trans e
  rw [←e']
  change a^(k:Int)≤b^(k:Int)
  rw [zpow_natCast,zpow_natCast]
  exact natBaseLE h k

theorem baseLT (hn : 0<n) (h : a<b) : a^n<b^n := by
  apply exactLT hn
  intro k e
  have e' := (zeroPlusCast k.succ).symm.trans e
  rw [←e']
  change a^(k.succ:Int)<b^(k.succ:Int)
  rw [zpow_natCast,zpow_natCast]
  exact natBaseLT h k

variable (G)
theorem baseStrict (hn : 0<n) : StrictMono ((·^n) : G→G) := fun _ _ h => baseLT hn h
theorem baseMono (hn : 0≤n) : Monotone ((·^n) : G→G) := fun _ _ h => baseLE hn h

end OrderedGroup

section LinearGroup
variable {G : Type u} [grp : CommGroup G] [ord : LinearOrder G]
local instance cleanPartial : PartialOrder G := ord.toPartialOrder
local instance cleanLinearGroup : Group G := grp.toGroup
local instance cleanLinearDivInv : DivInvMonoid G := grp.toGroup.toDivInvMonoid
local instance cleanLinearPow : Pow G Int := @ZPow.toPow G grp.toGroup.toDivInvMonoid.toZPow
variable [IsOrderedMonoid G] {n : Int} {a b : G}

theorem baseLeIff {G : Type u} [grp : CommGroup G] [ord : LinearOrder G] [IsOrderedMonoid G] {n : Int} {a b : G} (hn : 0<n) : a^n≤b^n ↔ a≤b :=
  ⟨fun h=> le_of_not_gt (fun hn'=>not_le_of_gt (baseLT hn hn') h),
   fun h=>baseLE ((preorderCF.lt_iff_le_not_ge 0 n).mp hn).1 h⟩

theorem baseLtIff {G : Type u} [grp : CommGroup G] [ord : LinearOrder G] [IsOrderedMonoid G] {n : Int} {a b : G} (hn : 0<n) : a^n<b^n ↔ a<b :=
  ⟨fun h=> lt_of_not_ge (fun hn'=>not_le_of_gt h
       (baseLE ((preorderCF.lt_iff_le_not_ge 0 n).mp hn).1 hn')),
   fun h=>baseLT hn h⟩

end LinearGroup
end Peanlib.CloudOrderedZPow
