import IntCastArithmeticPort
import Mathlib.Algebra.Group.NatPowAssoc
namespace Peanlib.CloudPowerCast
open Peanlib.CloudNatCastMapPrime
open Peanlib.CloudIntCastArithmetic
universe u
set_option linter.unusedSectionVars false

-- Finite natural arithmetic identities justified by the checked PA finite
-- predecessor propagation root.  No arbitrary supplied carrier arithmetic
-- is assumed except the original class fields.
private theorem addAssocCF (a b c : Nat) : (a+b)+c=a+(b+c) := by
  refine propagate (fun k => (a+b)+k=a+(b+k)) ?_ ?_ c
  · rw [Nat.add_zero,Nat.add_zero]
  · intro k h; rw [Nat.add_succ,Nat.add_succ,Nat.add_succ,h]
private theorem addCommCF (a b : Nat) : a+b=b+a := by
  refine propagate (fun k => a+k=k+a) ?_ ?_ b
  · rw [Nat.add_zero,Nat.zero_add]
  · intro k h; rw [Nat.add_succ,Nat.succ_add,h]
private theorem mulCommCF (a b : Nat) : a*b=b*a := by
  refine propagate (fun k => a*k=k*a) ?_ ?_ b
  · rw [Nat.mul_zero,Nat.zero_mul]
  · intro k h; rw [Nat.mul_succ,Nat.succ_mul,h,addCommCF]
section Assoc
variable {M : Type u} [MulOneClass M] [Pow M Nat] [NatPowAssoc M]
theorem powerMulAssoc (k m n : Nat) (x : M) :
    (x^k*x^m)*x^n=x^k*(x^m*x^n) := by
  calc
    (x^k*x^m)*x^n = x^((k+m)+n) := by rw [NatPowAssoc.npow_add (k+m) n,NatPowAssoc.npow_add k m]
    _ = x^(k+(m+n)) := congrArg (fun a : Nat=>x^a) (addAssocCF k m n)
    _ = x^k*(x^m*x^n) := by rw [NatPowAssoc.npow_add k (m+n),NatPowAssoc.npow_add m n]
theorem powerMulComm (m n : Nat) (x : M) : x^m*x^n=x^n*x^m := by
  calc
    x^m*x^n=x^(m+n) := (NatPowAssoc.npow_add m n x).symm
    _=x^(n+m) := congrArg (fun k : Nat=>x^k) (addCommCF m n)
    _=x^n*x^m := NatPowAssoc.npow_add n m x

theorem powerMul (x : M) (m n : Nat) : x^(m*n)=(x^m)^n := by
  refine propagate (fun k=>x^(m*k)=(x^m)^k) ?_ ?_ n
  · rw [Nat.mul_zero,NatPowAssoc.npow_zero,NatPowAssoc.npow_zero]
  · intro k h
    rw [Nat.mul_succ,NatPowAssoc.npow_add (m*k) m,h]
    exact ((NatPowAssoc.npow_add k 1 (x^m)).trans (congrArg (fun z=> (x^m)^k*z) (NatPowAssoc.npow_one (x^m)))).symm

theorem powerMulPrime (x : M) (m n : Nat) : x^(m*n)=(x^n)^m := by
  rw [mulCommCF]
  exact powerMul x n m
end Assoc

local instance cleanNeg {R : Type u} [g : AddGroupWithOne R] : Neg R :=
  g.toAddGroup.toSubNegMonoid.toNeg
local instance cleanZero {R : Type u} [g : AddGroupWithOne R] : Zero R :=
  g.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toZero

theorem negPowerAssoc {R : Type u} [NonAssocRing R] [Pow R Nat] [NatPowAssoc R]
    (a b : R) (k : Nat) : (-1:R)^k*a*b=(-1:R)^k*(a*b) := by
  refine propagate (fun n => (-1:R)^n*a*b=(-1:R)^n*(a*b)) ?_ ?_ k
  · rw [NatPowAssoc.npow_zero,one_mul,one_mul]
  · intro n h
    change (-1:R)^(n+1)*a*b=(-1:R)^(n+1)*(a*b)
    rw [NatPowAssoc.npow_add n 1,NatPowAssoc.npow_one,mul_neg,mul_one,neg_mul,neg_mul,h,neg_mul]

-- Actual native natural powers in the original supplied nonassociative
-- semiring, with the entire independent Pow/NatPowAssoc instances preserved.
private theorem natMulCast {R : Type u} [NonAssocSemiring R] (n m : Nat) :
    ((n*m : Nat) : R) = (n:R)*m := by
  refine propagate (fun k=>((n*k : Nat):R)=(n:R)*k) ?_ ?_ m
  · rw [Nat.mul_zero,Nat.cast_zero,mul_zero]
  · intro k h; rw [Nat.mul_succ,nAdd,h,Nat.cast_succ,mul_add,mul_one]

theorem castNatPower (R : Type u) [NonAssocSemiring R] [Pow R Nat] [NatPowAssoc R]
    (n m : Nat) : ((Nat.pow n m : Nat) : R) = (n:R)^m := by
  refine propagate (fun k=>((Nat.pow n k : Nat):R)=(n:R)^k) ?_ ?_ m
  · change ((1 : Nat):R)=(n:R)^0
    rw [Nat.cast_one,NatPowAssoc.npow_zero]
  · intro k h
    change ((Nat.pow n k * n : Nat):R)=(n:R)^k.succ
    rw [natMulCast,h]
    exact ((NatPowAssoc.npow_add k 1 (n:R)).trans (congrArg (fun z => (n:R)^k*z) (NatPowAssoc.npow_one (n:R)))).symm
end Peanlib.CloudPowerCast
#print axioms Peanlib.CloudPowerCast.powerMulAssoc
#print axioms Peanlib.CloudPowerCast.powerMulComm
#print axioms Peanlib.CloudPowerCast.powerMul
#print axioms Peanlib.CloudPowerCast.powerMulPrime
#print axioms Peanlib.CloudPowerCast.negPowerAssoc
#print axioms Peanlib.CloudPowerCast.castNatPower
