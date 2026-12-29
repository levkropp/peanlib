-- Source-only next batch draft; no proof credit until official stock and fresh source gates.
import GroupPowerPort
import Mathlib.Algebra.Group.Basic

namespace Peanlib.CloudGroupPowerBasic
open Peanlib.CloudGroupPower Peanlib.CloudNatCastMapPrime
universe u
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

section DivisionMonoid
variable {G : Type u} [d : DivisionMonoid G]
local instance cleanDivInv : DivInvMonoid G := d.toDivInvMonoid
local instance cleanMonoid : Monoid G := d.toDivInvMonoid.toMonoid
local instance cleanMulOne : MulOneClass G := d.toDivInvMonoid.toMonoid.toMulOneClass
local instance cleanOne : One G := d.toDivInvMonoid.toMonoid.toMulOneClass.toOne
local instance cleanMul : Mul G := d.toDivInvMonoid.toMonoid.toMulOneClass.toMul
local instance cleanInv : Inv G := d.toDivInvMonoid.toInv
local instance cleanPowInt : Pow G Int := @ZPow.toPow G d.toDivInvMonoid.toZPow
local instance cleanPowNat : Pow G Nat := @NPow.toPow G d.toDivInvMonoid.toMonoid.toNPow
local instance cleanDiv : Div G := d.toDivInvMonoid.toDiv

private theorem invOne : (1:G)⁻¹=1 := d.inv_eq_of_mul 1 1 (one_mul _)
private theorem invInv (a : G) : a⁻¹⁻¹=a := d.toInvolutiveInv.inv_inv a

theorem invNatPower {G : Type u} [d : DivisionMonoid G] (a : G) : ∀ n : Nat, a⁻¹^n=(a^n)⁻¹ := by
  intro n
  refine propagate (fun k => a⁻¹^k=(a^k)⁻¹) ?_ ?_ n
  · rw [pow_zero,pow_zero,invOne]
  · intro k h; rw [leftSucc a⁻¹ k,pow_succ a k,h,d.mul_inv_rev]

theorem oneSignedPower {G : Type u} [d : DivisionMonoid G] : ∀ n : Int, (1:G)^n=1 := by
  intro n
  cases n with
  | ofNat k =>
    change (1:G)^(k:Int)=1
    rw [natCastZPower,onePower]
  | negSucc k => rw [negSuccZPower,onePower,invOne]

theorem negSignedPower {G : Type u} [d : DivisionMonoid G] (a : G) : ∀ n : Int, a^(-n)=(a^n)⁻¹ := by
  intro n
  cases n with
  | ofNat n =>
    cases n with
    | zero =>
      change a^(0:Int)=(a^(0:Int))⁻¹
      rw [DivInvMonoid.zpow_zero',invOne]
    | succ n =>
      change a^(Int.negSucc n)=(a^(n.succ:Int))⁻¹
      exact DivInvMonoid.zpow_neg' n a
  | negSucc n =>
    change a^(n.succ:Int)=(a^(Int.negSucc n))⁻¹
    rw [negSuccZPower,natCastZPower,invInv]

theorem inverseSignedPower {G : Type u} [d : DivisionMonoid G] (a : G) : ∀ n : Int, a⁻¹^n=(a^n)⁻¹ := by
  intro n
  cases n with
  | ofNat k =>
    change a⁻¹^(k:Int)=(a^(k:Int))⁻¹
    rw [natCastZPower,natCastZPower,invNatPower]
  | negSucc k => rw [negSuccZPower,negSuccZPower,invNatPower]

theorem oneDivNatPower {G : Type u} [d : DivisionMonoid G] (a : G) (n : Nat) : (1/a)^n=1/a^n := by
  rw [d.toDivInvMonoid.div_eq_mul_inv,d.toDivInvMonoid.div_eq_mul_inv,one_mul,one_mul,invNatPower]

theorem oneDivSignedPower {G : Type u} [d : DivisionMonoid G] (a : G) (n : Int) : (1/a)^n=1/a^n := by
  rw [d.toDivInvMonoid.div_eq_mul_inv,d.toDivInvMonoid.div_eq_mul_inv,one_mul,one_mul,inverseSignedPower]

theorem signedMulPower (a : G) : ∀ m n : Int, a^(m*n)=(a^m)^n := by
  intro m n
  cases m with
  | ofNat m =>
    cases n with
    | ofNat n =>
      change a^((m*n:Nat):Int)=(a^(m:Int))^(n:Int)
      rw [natCastZPower,natCastZPower a m,natCastZPower,mulPower]
    | negSucc n =>
      change a^(-((m*n.succ:Nat):Int))=(a^(m:Int))^(Int.negSucc n)
      rw [negSignedPower,natCastZPower,natCastZPower a m,negSuccZPower,mulPower]
  | negSucc m =>
    cases n with
    | ofNat n =>
      change a^(-((m.succ*n:Nat):Int))=(a^(Int.negSucc m))^(n:Int)
      rw [negSignedPower,natCastZPower,negSuccZPower,natCastZPower,invNatPower,mulPower]
    | negSucc n =>
      change a^((m.succ*n.succ:Nat):Int)=(a^(Int.negSucc m))^(Int.negSucc n)
      rw [natCastZPower,negSuccZPower,negSuccZPower,invNatPower,invInv,mulPower]

-- Addition of signed powers is a separate group (not merely division monoid) path.
-- Repair Int.mul_comm if it leaks an axiom, by constructor-wise Nat multiplication commutativity.
private theorem intMulComm (m n : Int) : m*n=n*m := by
  cases m with
  | ofNat m =>
    cases n with
    | ofNat n => exact congrArg Int.ofNat (Nat.mul_comm m n)
    | negSucc n => exact congrArg Int.negOfNat (Nat.mul_comm m n.succ)
  | negSucc m =>
    cases n with
    | ofNat n => exact congrArg Int.negOfNat (Nat.mul_comm m.succ n)
    | negSucc n => exact congrArg Int.ofNat (Nat.mul_comm m.succ n.succ)

theorem signedMulPowerRev (a : G) (m n : Int) : a^(m*n)=(a^n)^m := by
  rw [intMulComm m n]
  exact signedMulPower a n m

theorem signedPowerComm (a : G) (m n : Int) : (a^m)^n=(a^n)^m :=
  (signedMulPower a m n).symm.trans (signedMulPowerRev a m n)

end DivisionMonoid

section CommDivision
variable {G : Type u} [d : DivisionCommMonoid G]
local instance cleanDivision : DivisionMonoid G := d.toDivisionMonoid
local instance commCleanDivInv : DivInvMonoid G := d.toDivisionMonoid.toDivInvMonoid
local instance commCleanPowInt : Pow G Int := @ZPow.toPow G d.toDivisionMonoid.toDivInvMonoid.toZPow
local instance commCleanPowNat : Pow G Nat := @NPow.toPow G d.toDivisionMonoid.toDivInvMonoid.toMonoid.toNPow
local instance commCleanInv : Inv G := d.toDivisionMonoid.toDivInvMonoid.toInv

theorem signedProductPower (a b : G) : ∀ n : Int, (a*b)^n=a^n*b^n := by
  intro n
  cases n with
  | ofNat k =>
    change (a*b)^(k:Int)=a^(k:Int)*b^(k:Int)
    rw [natCastZPower,natCastZPower,natCastZPower,commutativeProductPower]
  | negSucc k =>
    rw [negSuccZPower,negSuccZPower,negSuccZPower,commutativeProductPower,
      d.toDivisionMonoid.mul_inv_rev,mul_comm (b^k.succ)⁻¹]

theorem natQuotientPower (a b : G) (n : Nat) : (a/b)^n=a^n/b^n := by
  rw [d.toDivisionMonoid.toDivInvMonoid.div_eq_mul_inv,
      d.toDivisionMonoid.toDivInvMonoid.div_eq_mul_inv,
      commutativeProductPower,invNatPower]

theorem signedQuotientPower (a b : G) (n : Int) : (a/b)^n=a^n/b^n := by
  rw [d.toDivisionMonoid.toDivInvMonoid.div_eq_mul_inv,
      d.toDivisionMonoid.toDivInvMonoid.div_eq_mul_inv,signedProductPower,inverseSignedPower]
end CommDivision

end Peanlib.CloudGroupPowerBasic
