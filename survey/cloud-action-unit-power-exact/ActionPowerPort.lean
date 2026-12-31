import HomPowerDraft
import GroupPowerPort
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Group.Commute.Units
namespace Peanlib.CloudActionPower
open Peanlib.CloudHomPower Peanlib.CloudNatCastMapPrime
universe u v
private def actionHom {M:Type u} {A:Type v} [Monoid M] [Monoid A] [MulDistribMulAction M A] (r:M) : A→*A where
  toFun := (r • ·)
  map_one' := smul_one r
  map_mul' := smul_mul' r
theorem smulPow {M:Type u} {A:Type v} [Monoid M] [Monoid A] [MulDistribMulAction M A] (r:M) (x:A) (n:Nat) :
    r • x^n = (r • x)^n := homNatPow (actionHom r) x n
theorem smulZpow {M:Type u} {A:Type v} [Monoid M] [Group A] [MulDistribMulAction M A] (r:M) (x:A) (n:Int) :
    r • x^n = (r • x)^n := homSignedPow (actionHom r) x n
open Peanlib.CloudGroupPower
private def unitNat {A:Type u} [Monoid A] (n:Nat) (a:Aˣ) : Aˣ :=
  ⟨a.val^n,a.inv^n,productOnePower n a.val_inv,productOnePower n a.inv_val⟩
private def unitSigned {A:Type u} [Monoid A] (n:Int) (a:Aˣ) : Aˣ :=
  match n with
  | .ofNat k=>unitNat k a
  | .negSucc k=>(unitNat (k+1) a)⁻¹
private theorem zNat {A:Type u} [DivInvMonoid A] (a:A) (n:Nat) : a^(n:Int)=a^n := by
  refine propagate (fun k=>a^(k:Int)=a^k) ?_ ?_ n
  · exact (DivInvMonoid.zpow_zero' a).trans (pow_zero a).symm
  · intro k h;exact (DivInvMonoid.zpow_succ' k a).trans ((congrArg (fun t=>t*a) h).trans (pow_succ a k).symm)
private theorem zNeg {A:Type u} [DivInvMonoid A] (a:A) (n:Nat) : a^(Int.negSucc n)=(a^(n+1))⁻¹ :=
  (DivInvMonoid.zpow_neg' n a).trans (congrArg Inv.inv (zNat a n.succ))
theorem unitZpow {A:Type u} [h:DivisionMonoid A] (a:Aˣ) (n:Int) :
    (unitSigned n a).val = a.val^n := by
  cases n with
  | ofNat k=>exact (zNat a.val k).symm
  | negSucc k=>
    change a.inv^(k+1)=a.val^(Int.negSucc k)
    rw [zNeg]
    exact (h.inv_eq_of_mul _ _ (productOnePower (k+1) a.val_inv)).symm
private def addUnitNat {A:Type u} [AddMonoid A] (n:Nat) (a:AddUnits A) : AddUnits A :=
  ⟨n•a.val,n•a.neg,sumScalarEqZero n a.val_neg,sumScalarEqZero n a.neg_val⟩
private def addUnitSigned {A:Type u} [AddMonoid A] (n:Int) (a:AddUnits A) : AddUnits A :=
  match n with
  | .ofNat k=>addUnitNat k a
  | .negSucc k=> -(addUnitNat (k+1) a)
private theorem zNatAdd {A:Type u} [SubNegMonoid A] (a:A) (n:Nat) : (n:Int)•a=n•a := by
  refine propagate (fun k=>(k:Int)•a=k•a) ?_ ?_ n
  · exact (SubNegMonoid.zsmul_zero' a).trans (zero_nsmul a).symm
  · intro k h;exact (SubNegMonoid.zsmul_succ' k a).trans ((congrArg (fun t=>t+a) h).trans (succ_nsmul a k).symm)
private theorem zNegAdd {A:Type u} [SubNegMonoid A] (a:A) (n:Nat) : (Int.negSucc n)•a= -((n+1)•a) :=
  (SubNegMonoid.zsmul_neg' n a).trans (congrArg Neg.neg (zNatAdd a n.succ))
theorem addUnitZsmul {A:Type u} [h:SubtractionMonoid A] (a:AddUnits A) (n:Int) :
    (addUnitSigned n a).val = n•a.val := by
  cases n with
  | ofNat k=>exact (zNatAdd a.val k).symm
  | negSucc k=>
    change (k+1)•a.neg=(Int.negSucc k)•a.val
    rw [zNegAdd]
    exact (h.neg_eq_of_add _ _ (sumScalarEqZero (k+1) a.val_neg)).symm
private def unitOfPower {A:Type u} [Monoid A] {n:Nat} {a:A} (ha:a^n=1) (hn:n≠0) : Aˣ :=
  ⟨a,a^(n-1)*1, by rw [mul_one,powPredLeft hn a,ha], by rw [mul_one,powPredRight hn a,ha]⟩
theorem powOfUnit {A:Type u} [Monoid A] {n:Nat} {a:A} (ha:a^n=1) (hn:n≠0) :
    unitNat n (unitOfPower ha hn) = (1:Aˣ) :=
  Units.ext ha
private theorem predAddLeft {A:Type u} [AddMonoid A] {n:Nat} (hn:n≠0) (a:A) : a+(n-1)•a=n•a := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ k=>exact (addScalarSwap a k).symm.trans (succ_nsmul a k).symm
private theorem predAddRight {A:Type u} [AddMonoid A] {n:Nat} (hn:n≠0) (a:A) : (n-1)•a+a=n•a := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ k=>exact (succ_nsmul a k).symm
private def addUnitOfScalar {A:Type u} [AddMonoid A] {n:Nat} {a:A} (ha:n•a=0) (hn:n≠0) : AddUnits A :=
  ⟨a,(n-1)•a+0, by rw [add_zero,predAddLeft hn a,ha], by rw [add_zero,predAddRight hn a,ha]⟩
theorem smulOfAddUnit {A:Type u} [AddMonoid A] {n:Nat} {a:A} (ha:n•a=0) (hn:n≠0) :
    addUnitNat n (addUnitOfScalar ha hn) = (0:AddUnits A) :=
  AddUnits.ext ha
theorem unitNatVal {A:Type u} [Monoid A] (a:Aˣ) (n:Nat) :
    (unitNat n a).val=a.val^n := rfl
theorem unitNatInv {A:Type u} [Monoid A] (a:Aˣ) (n:Nat) :
    (unitNat n a).inv=a.inv^n := rfl
theorem addUnitNatVal {A:Type u} [AddMonoid A] (a:AddUnits A) (n:Nat) :
    (addUnitNat n a).val=n•a.val := rfl
theorem addUnitNatNeg {A:Type u} [AddMonoid A] (a:AddUnits A) (n:Nat) :
    (addUnitNat n a).neg=n•a.neg := rfl
end Peanlib.CloudActionPower
#print axioms Peanlib.CloudActionPower.smulPow
#print axioms Peanlib.CloudActionPower.smulZpow
#print axioms Peanlib.CloudActionPower.unitZpow
#print axioms Peanlib.CloudActionPower.addUnitZsmul
#print axioms Peanlib.CloudActionPower.powOfUnit
#print axioms Peanlib.CloudActionPower.smulOfAddUnit
