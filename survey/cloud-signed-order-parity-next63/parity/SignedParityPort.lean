import GroupPowerPort
import IntCastArithmeticPort
import Mathlib.Algebra.Ring.Int.Parity
namespace Peanlib.CloudSignedParity
open Peanlib.CloudGroupPower Peanlib.CloudIntCastArithmetic Peanlib.Compare
universe u
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

section NatNeg
variable {G : Type u} [Monoid G] [HasDistribNeg G]
private theorem evenNatNeg (a : G) (k : Nat) : (-a)^(k+k) = a^(k+k) := by
  rw [← double,mulPower,mulPower]
  have e : (-a)^2=a^2 := by
    rw [pow_succ,pow_succ,pow_zero,one_mul,pow_succ,pow_succ,pow_zero,one_mul,
      HasDistribNeg.neg_mul,HasDistribNeg.mul_neg,InvolutiveNeg.neg_neg]
  rw [e]
private theorem oddNatNeg (a : G) (k : Nat) : (-a)^(2*k+1) = -(a^(2*k+1)) := by
  rw [pow_succ,pow_succ,double,evenNatNeg,mul_neg]
end NatNeg

section SignedNeg
variable {G : Type u} [d : DivisionMonoid G] [HasDistribNeg G]
local instance cleanDivInv : DivInvMonoid G := d.toDivInvMonoid
local instance cleanInv : Inv G := d.toDivInvMonoid.toInv
local instance cleanMonoid : Monoid G := d.toDivInvMonoid.toMonoid
local instance cleanMulOne : MulOneClass G := d.toDivInvMonoid.toMonoid.toMulOneClass
local instance cleanOne : One G := d.toDivInvMonoid.toMonoid.toMulOneClass.toOne
local instance cleanMul : Mul G := d.toDivInvMonoid.toMonoid.toMulOneClass.toMul
local instance cleanPowInt : Pow G Int := @ZPow.toPow G d.toDivInvMonoid.toZPow
local instance cleanPowNat : Pow G Nat := @NPow.toPow G d.toDivInvMonoid.toMonoid.toNPow

private theorem invNegOne : (-1:G)⁻¹ = -1 := by
  apply d.inv_eq_of_mul
  rw [HasDistribNeg.neg_mul,HasDistribNeg.mul_neg,InvolutiveNeg.neg_neg,mul_one]

private theorem invNeg (a : G) : (-a)⁻¹ = -(a⁻¹) := by
  calc
    (-a)⁻¹ = ((-1)*a)⁻¹ := by rw [HasDistribNeg.neg_mul,one_mul]
    _ = a⁻¹ * (-1)⁻¹ := d.mul_inv_rev _ _
    _ = -(a⁻¹) := by rw [invNegOne,HasDistribNeg.mul_neg,mul_one]

private theorem oddNegativeIndex (k : Nat) : (2:Int)*(Int.negSucc k)+1 = Int.negSucc (k+k) := by
  change Int.negOfNat (2*k.succ) + Int.ofNat 1 = Int.negSucc (k+k)
  rw [Nat.mul_succ,double]
  rfl

theorem evenZPower {n : Int} (h : Even n) (a : G) : (-a)^n=a^n := by
  obtain ⟨k,rfl⟩ := h
  cases k with
  | ofNat k =>
    change (-a)^((k+k:Nat):Int)=a^((k+k:Nat):Int)
    rw [natCastZPower,natCastZPower]
    exact evenNatNeg a k
  | negSucc k =>
    change (-a)^(Int.negSucc (k+k+1))=a^(Int.negSucc (k+k+1))
    rw [negSuccZPower,negSuccZPower]
    have e : k+k+1+1=(k+1)+(k+1) := by
      calc
        k+k+1+1 = (k+k).succ.succ := rfl
        _ = ((k+1)+k).succ := congrArg Nat.succ (Nat.succ_add k k).symm
        _ = (k+1)+(k+1) := (Nat.add_succ (k+1) k).symm
    rw [e,evenNatNeg]

private theorem oneZCF (n : Int) : (1:G)^n=1 := by
  cases n with
  | ofNat k =>
    change (1:G)^(k:Int)=1
    rw [natCastZPower,onePower]
  | negSucc k =>
    rw [negSuccZPower,onePower]
    exact d.inv_eq_of_mul 1 1 (one_mul _)

theorem evenZOne {G : Type u} [d : DivisionMonoid G] [HasDistribNeg G] {n : Int} (h : Even n) : (-1:G)^n=1 :=
  (evenZPower h 1).trans (oneZCF n)

theorem oddZPower {G : Type u} [d : DivisionMonoid G] [HasDistribNeg G] {n : Int} (h : ∃ k : Int, n = Int.add (Int.mul (Int.ofNat 2) k) (Int.ofNat 1)) (a : G) : (-a)^n= -(a^n) := by
  obtain ⟨k,rfl⟩ := h
  cases k with
  | ofNat k =>
    change (-a)^((2*k+1:Nat):Int)= -(a^((2*k+1:Nat):Int))
    rw [natCastZPower,natCastZPower]
    exact oddNatNeg a k
  | negSucc k =>
    change (-a)^((2:Int)*(Int.negSucc k)+1)= -(a^((2:Int)*(Int.negSucc k)+1))
    rw [oddNegativeIndex,negSuccZPower,negSuccZPower,←double,oddNatNeg,invNeg]

theorem oddZOne {G : Type u} [d : DivisionMonoid G] [HasDistribNeg G] {n : Int} (h : ∃ k : Int, n = Int.add (Int.mul (Int.ofNat 2) k) (Int.ofNat 1)) : (-1:G)^n= -1 :=
  (oddZPower h 1).trans (congrArg Neg.neg (oneZCF n))

end SignedNeg
end Peanlib.CloudSignedParity
