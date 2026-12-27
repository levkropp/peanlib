import CastMapPrimePort
import Mathlib.Data.Int.Cast.Lemmas
namespace Peanlib.CloudIntCastCentral
open Peanlib.CloudNatCastMapPrime
universe u
set_option linter.unusedSectionVars false
local instance cleanNeg {R : Type u} [g : AddGroupWithOne R] : Neg R :=
  g.toAddGroup.toSubNegMonoid.toNeg
local instance cleanZSMul {R : Type u} [g : AddGroupWithOne R] : ZSMul R :=
  g.toAddGroup.toSubNegMonoid.toZSMul

theorem negSuccCF {R : Type u} [AddGroupWithOne R] (n : Nat) :
    ((Int.negSucc n : Int) : R) = -(Nat.cast n.succ : R) :=
  AddGroupWithOne.intCast_negSucc n
section NonAssoc
variable {α : Type u} [NonAssocRing α]
theorem nCentral (n : Nat) (x : α) : Commute (n : α) x := by
  refine propagate (fun k => Commute (k : α) x) ?_ ?_ n
  · change ((0 : Nat) : α)*x=x*((0 : Nat):α)
    rw [Nat.cast_zero,zero_mul,mul_zero]
  · intro k h
    change (k.succ : α)*x=x*(k.succ : α)
    change (k : α)*x=x*k at h
    rw [Nat.cast_succ,add_mul,mul_add,h,one_mul,mul_one]

theorem iCentral : ∀ (n : Int) (x : α), Commute (n : α) x
  | (n : Nat), x => by rw [Int.cast_natCast]; exact nCentral n x
  | Int.negSucc n, x => by
    rw [negSuccCF]
    change -((n+1 : Nat) : α)*x=x*(-((n+1 : Nat) : α))
    rw [neg_mul,mul_neg,(nCentral (n+1) x).eq]

theorem iCastComm (n : Int) (x : α) : (n : α)*x=x*n := iCentral n x

theorem iCommuteCast (a : α) (n : Int) : Commute a (n : α) := (iCentral n a).symm

theorem nsmulRightCF (a : α) (n : Nat) : n • a = a*n := by
  refine propagate (fun k => k • a = a*k) ?_ ?_ n
  · rw [zero_nsmul,Nat.cast_zero,mul_zero]
  · intro k h; rw [succ_nsmul,h,Nat.cast_succ,mul_add,mul_one]

theorem zsmulLeft (a : α) : ∀ n : Int, n • a = (n : α)*a
  | (n : Nat) => by rw [natCast_zsmul,Int.cast_natCast,nsmulRightCF,(nCentral n a).eq]
  | Int.negSucc n => by
    rw [negSucc_zsmul,negSuccCF,nsmulRightCF,neg_mul,(nCentral (n+1) a).eq]

theorem zsmulRight (a : α) (n : Int) : n • a = a*n := (zsmulLeft a n).trans (iCentral n a)

theorem commuteIntLeft {a : α} {n : Int} : Commute (n : α) a := iCentral n a

theorem commuteIntRight {a : α} {n : Int} : Commute a (n : α) := iCommuteCast a n

end NonAssoc
section Ring
variable {α : Type u} [Ring α]
variable {a x y : α}
theorem semiIntMulRight (h : SemiconjBy a x y) (n : Int) :
    SemiconjBy a (n*x) (n*y) := by
  change a*x=y*a at h
  change a*((n : α)*x)=((n : α)*y)*a
  calc
    a*((n : α)*x) = (a*n)*x := (mul_assoc _ _ _).symm
    _ = ((n : α)*a)*x := congrArg (fun t : α => t*x) (iCommuteCast a n)
    _ = (n : α)*(a*x) := mul_assoc _ _ _
    _ = (n : α)*(y*a) := congrArg (fun t : α => (n : α)*t) h
    _ = ((n : α)*y)*a := (mul_assoc _ _ _).symm

theorem semiIntMulLeft (h : SemiconjBy a x y) (n : Int) :
    SemiconjBy (n*a) x y := by
  change a*x=y*a at h
  change ((n : α)*a)*x=y*((n : α)*a)
  calc
    ((n : α)*a)*x = (n : α)*(a*x) := mul_assoc _ _ _
    _ = (n : α)*(y*a) := congrArg (fun t : α => (n : α)*t) h
    _ = ((n : α)*y)*a := (mul_assoc _ _ _).symm
    _ = (y*n)*a := congrArg (fun t : α => t*a) (iCentral n y)
    _ = y*((n : α)*a) := mul_assoc _ _ _

theorem semiIntMulBoth (h : SemiconjBy a x y) (m n : Int) :
    SemiconjBy (m*a) (n*x) (n*y) := semiIntMulRight (semiIntMulLeft h m) n

theorem commuteIntMulRight {a b : α} (h : Commute a b) (m : Int) : Commute a (m*b) := semiIntMulRight h m

theorem commuteIntMulLeft {a b : α} (h : Commute a b) (m : Int) : Commute (m*a) b := semiIntMulLeft h m

theorem commuteIntMulBoth {a b : α} (h : Commute a b) (m n : Int) : Commute (m*a) (n*b) := semiIntMulBoth h m n

theorem selfIntMulRight (a : α) (n : Int) : Commute a (n*a) := commuteIntMulRight (show Commute a a from rfl) n

theorem selfIntMulLeft (a : α) (n : Int) : Commute (n*a) a := commuteIntMulLeft (show Commute a a from rfl) n

theorem selfIntMulBoth (a : α) (m n : Int) : Commute (m*a) (n*a) := commuteIntMulBoth (show Commute a a from rfl) m n

end Ring
end Peanlib.CloudIntCastCentral
#print axioms Peanlib.CloudIntCastCentral.iCentral
#print axioms Peanlib.CloudIntCastCentral.iCastComm
#print axioms Peanlib.CloudIntCastCentral.iCommuteCast
#print axioms Peanlib.CloudIntCastCentral.zsmulLeft
#print axioms Peanlib.CloudIntCastCentral.zsmulRight
#print axioms Peanlib.CloudIntCastCentral.commuteIntLeft
#print axioms Peanlib.CloudIntCastCentral.commuteIntRight
#print axioms Peanlib.CloudIntCastCentral.semiIntMulRight
#print axioms Peanlib.CloudIntCastCentral.semiIntMulLeft
#print axioms Peanlib.CloudIntCastCentral.semiIntMulBoth
#print axioms Peanlib.CloudIntCastCentral.commuteIntMulRight
#print axioms Peanlib.CloudIntCastCentral.commuteIntMulLeft
#print axioms Peanlib.CloudIntCastCentral.commuteIntMulBoth
#print axioms Peanlib.CloudIntCastCentral.selfIntMulRight
#print axioms Peanlib.CloudIntCastCentral.selfIntMulLeft
#print axioms Peanlib.CloudIntCastCentral.selfIntMulBoth
