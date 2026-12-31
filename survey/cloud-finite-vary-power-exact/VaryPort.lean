import CastMapPrimePort
import Mathlib.Algebra.Order.Monovary
namespace Peanlib.CloudFiniteVary
open Peanlib.CloudNatCastMapPrime
universe u v w
set_option linter.translateGenerateName false
set_option linter.unusedVariables false
@[to_additive smulMonoDirect]
theorem powMonoDirect {M:Type u} [CommMonoid M] [Preorder M] [IsOrderedMonoid M] {a b:M} (h:a≤b) (n:Nat) : a^n≤b^n := by
  refine propagate (fun k=>a^k≤b^k) ?_ ?_ n
  · rw [pow_zero,pow_zero]
  · intro k ih
    rw [pow_succ,pow_succ]
    exact le_trans (IsOrderedMonoid.mul_le_mul_left _ _ ih a) (IsOrderedMonoid.mul_le_mul_right _ _ h (b^k))
section GroupLeft
variable {I:Type u} {A:Type v} {B:Type w} [CommGroup A] [Preorder A] [IsOrderedMonoid A] [PartialOrder B] {s:Set I} {f:I→A} {g:I→B}
theorem monoOnPowLeft (h:MonovaryOn f g s) (n:Nat) : MonovaryOn (fun i=>f i^n) g s := fun _ hi _ hj hij=>powMonoDirect (h hi hj hij) n
theorem antiOnPowLeft (h:AntivaryOn f g s) (n:Nat) : AntivaryOn (fun i=>f i^n) g s := fun _ hi _ hj hij=>powMonoDirect (h hi hj hij) n
theorem monoPowLeft (h:Monovary f g) (n:Nat) : Monovary (fun i=>f i^n) g := fun _ _ hij=>powMonoDirect (h hij) n
theorem antiPowLeft (h:Antivary f g) (n:Nat) : Antivary (fun i=>f i^n) g := fun _ _ hij=>powMonoDirect (h hij) n
end GroupLeft
section AddGroupLeft
variable {I:Type u} {A:Type v} {B:Type w} [AddCommGroup A] [Preorder A] [IsOrderedAddMonoid A] [PartialOrder B] {s:Set I} {f:I→A} {g:I→B}
theorem monoOnSmulLeft (h:MonovaryOn f g s) (n:Nat) : MonovaryOn (fun i=>n•f i) g s := fun _ hi _ hj hij=>smulMonoDirect (h hi hj hij) n
theorem antiOnSmulLeft (h:AntivaryOn f g s) (n:Nat) : AntivaryOn (fun i=>n•f i) g s := fun _ hi _ hj hij=>smulMonoDirect (h hi hj hij) n
theorem monoSmulLeft (h:Monovary f g) (n:Nat) : Monovary (fun i=>n•f i) g := fun _ _ hij=>smulMonoDirect (h hij) n
theorem antiSmulLeft (h:Antivary f g) (n:Nat) : Antivary (fun i=>n•f i) g := fun _ _ hij=>smulMonoDirect (h hij) n
end AddGroupLeft
section Reflect
variable {M:Type u} [CommMonoid M] [l:LinearOrder M]
local instance (priority:=4000) cleanPartial : PartialOrder M := l.toPartialOrder
local instance (priority:=4000) cleanPreorder : Preorder M := l.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLE : LE M := l.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT M := l.toPartialOrder.toPreorder.toLT
variable [IsOrderedMonoid M]
@[to_additive reflectSmulDirect]
theorem reflectPowDirect {a b:M} {n:Nat} (h:a^n<b^n) : a<b := by
  cases l.le_total a b with
  | inl e=>exact lt_of_le_of_ne e (fun eq=>by subst b;exact lt_irrefl _ h)
  | inr e=>exact False.elim (not_lt_of_ge (powMonoDirect e n) h)
end Reflect
section GroupRight
variable {I:Type u} {A:Type v} {B:Type w} [Preorder A] [CommGroup B] [l:LinearOrder B]
local instance (priority:=4000) rightPartial : PartialOrder B := l.toPartialOrder
local instance (priority:=4000) rightPreorder : Preorder B := l.toPartialOrder.toPreorder
local instance (priority:=4000) rightLE : LE B := l.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) rightLT : LT B := l.toPartialOrder.toPreorder.toLT
variable [IsOrderedMonoid B] {s:Set I} {f:I→A} {g:I→B}
theorem monoOnPowRight (h:MonovaryOn f g s) (n:Nat) : MonovaryOn f (fun i=>g i^n) s := fun _ hi _ hj hij=>h hi hj (reflectPowDirect hij)
theorem antiOnPowRight (h:AntivaryOn f g s) (n:Nat) : AntivaryOn f (fun i=>g i^n) s := fun _ hi _ hj hij=>h hi hj (reflectPowDirect hij)
theorem monoPowRight (h:Monovary f g) (n:Nat) : Monovary f (fun i=>g i^n) := fun _ _ hij=>h (reflectPowDirect hij)
theorem antiPowRight (h:Antivary f g) (n:Nat) : Antivary f (fun i=>g i^n) := fun _ _ hij=>h (reflectPowDirect hij)
end GroupRight
section AddGroupRight
variable {I:Type u} {A:Type v} {B:Type w} [Preorder A] [AddCommGroup B] [l:LinearOrder B]
local instance (priority:=4000) rightAddPartial : PartialOrder B := l.toPartialOrder
local instance (priority:=4000) rightAddPreorder : Preorder B := l.toPartialOrder.toPreorder
local instance (priority:=4000) rightAddLE : LE B := l.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) rightAddLT : LT B := l.toPartialOrder.toPreorder.toLT
variable [IsOrderedAddMonoid B] {s:Set I} {f:I→A} {g:I→B}
theorem monoOnSmulRight (h:MonovaryOn f g s) (n:Nat) : MonovaryOn f (fun i=>n•g i) s := fun _ hi _ hj hij=>h hi hj (reflectSmulDirect hij)
theorem antiOnSmulRight (h:AntivaryOn f g s) (n:Nat) : AntivaryOn f (fun i=>n•g i) s := fun _ hi _ hj hij=>h hi hj (reflectSmulDirect hij)
theorem monoSmulRight (h:Monovary f g) (n:Nat) : Monovary f (fun i=>n•g i) := fun _ _ hij=>h (reflectSmulDirect hij)
theorem antiSmulRight (h:Antivary f g) (n:Nat) : Antivary f (fun i=>n•g i) := fun _ _ hij=>h (reflectSmulDirect hij)
end AddGroupRight
section Semiring
variable {M:Type u} [Semiring M] [PartialOrder M] [r:IsOrderedRing M]
private theorem mulNN {a b:M} (ha:0≤a) (hb:0≤b) : 0≤a*b := by
  have h:=r.toPosMulMono.mul_le_mul_of_nonneg_left ha hb
  rw [mul_zero] at h
  exact h
private theorem powNN {a:M} (ha:0≤a) (n:Nat) : 0≤a^n := by
  refine propagate (fun k=>0≤a^k) ?_ ?_ n
  · rw [pow_zero];exact r.toZeroLEOneClass.zero_le_one
  · intro k ih;rw [pow_succ];exact mulNN ih ha
theorem powMonoNN {a b:M} (ha:0≤a) (h:a≤b) (n:Nat) : a^n≤b^n := by
  refine propagate (fun k=>a^k≤b^k) ?_ ?_ n
  · rw [pow_zero,pow_zero]
  · intro k ih;rw [pow_succ,pow_succ]
    exact le_trans (r.toMulPosMono.mul_le_mul_of_nonneg_right ha ih) (r.toPosMulMono.mul_le_mul_of_nonneg_left (powNN (le_trans ha h) k) h)
end Semiring
section SemiringLeft
variable {I:Type u} {A:Type v} {B:Type w} [Semiring A] [PartialOrder A] [IsOrderedRing A] [PartialOrder B] {s:Set I} {f:I→A} {g:I→B}
theorem monoOnPowLeftZero (hf:∀ i∈s,0≤f i) (h:MonovaryOn f g s) (n:Nat) : MonovaryOn (fun i=>f i^n) g s :=
  fun i hi j hj hij=>powMonoNN (hf i hi) (h hi hj hij) n
theorem antiOnPowLeftZero (hf:∀ i∈s,0≤f i) (h:AntivaryOn f g s) (n:Nat) : AntivaryOn (fun i=>f i^n) g s :=
  fun i hi j hj hij=>powMonoNN (hf j hj) (h hi hj hij) n
theorem monoPowLeftZero (hf:∀ i,0≤f i) (h:Monovary f g) (n:Nat) : Monovary (fun i=>f i^n) g :=
  fun i j hij=>powMonoNN (hf i) (h hij) n
theorem antiPowLeftZero (hf:∀ i,0≤f i) (h:Antivary f g) (n:Nat) : Antivary (fun i=>f i^n) g :=
  fun i j hij=>powMonoNN (hf j) (h hij) n
end SemiringLeft
section StrictSemiring
variable {M:Type u} [Semiring M] [l:LinearOrder M]
local instance (priority:=4000) srPartial : PartialOrder M := l.toPartialOrder
local instance (priority:=4000) srPreorder : Preorder M := l.toPartialOrder.toPreorder
local instance (priority:=4000) srLE : LE M := l.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) srLT : LT M := l.toPartialOrder.toPreorder.toLT
variable [r:IsStrictOrderedRing M]
private theorem posMulWeak {a b c:M} (hc:0≤c) (h:a≤b) : c*a≤c*b := by
  cases l.toDecidableEq c 0 with
  | isTrue e=>rw [e,zero_mul,zero_mul]
  | isFalse e=>
    cases l.toDecidableEq a b with
    | isTrue h'=>rw [h']
    | isFalse h'=>exact le_of_lt (r.toPosMulStrictMono.mul_lt_mul_of_pos_left (lt_of_le_of_ne hc (fun he=>e he.symm)) (lt_of_le_of_ne h h'))
private theorem mulPosWeak {a b c:M} (hc:0≤c) (h:a≤b) : a*c≤b*c := by
  cases l.toDecidableEq c 0 with
  | isTrue e=>rw [e,mul_zero,mul_zero]
  | isFalse e=>
    cases l.toDecidableEq a b with
    | isTrue h'=>rw [h']
    | isFalse h'=>exact le_of_lt (r.toMulPosStrictMono.mul_lt_mul_of_pos_right (lt_of_le_of_ne hc (fun he=>e he.symm)) (lt_of_le_of_ne h h'))
private theorem orderedCF : IsOrderedRing M where
  toIsOrderedAddMonoid := r.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid
  toZeroLEOneClass := r.toZeroLEOneClass
  toPosMulMono := ⟨@fun c hc a b h=>posMulWeak (a:=a) (b:=b) (c:=c) hc h⟩
  toMulPosMono := ⟨@fun c hc a b h=>mulPosWeak (a:=a) (b:=b) (c:=c) hc h⟩
theorem reflectPowNN {a b:M} (ha:0≤a) (hb:0≤b) {n:Nat} (h:a^n<b^n) : a<b := by
  let : IsOrderedRing M := orderedCF
  cases l.le_total a b with
  | inl e=>exact lt_of_le_of_ne e (fun eq=>by subst b;exact lt_irrefl _ h)
  | inr e=>exact False.elim (not_lt_of_ge (powMonoNN hb e n) h)
end StrictSemiring
section SemiringRight
variable {I:Type u} {A:Type v} {B:Type w} [lA:LinearOrder A] [Semiring B] [lB:LinearOrder B]
local instance (priority:=4000) aPartial : PartialOrder A := lA.toPartialOrder
local instance (priority:=4000) aPreorder : Preorder A := lA.toPartialOrder.toPreorder
local instance (priority:=4000) aLE : LE A := lA.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) aLT : LT A := lA.toPartialOrder.toPreorder.toLT
local instance (priority:=4000) bPartial : PartialOrder B := lB.toPartialOrder
local instance (priority:=4000) bPreorder : Preorder B := lB.toPartialOrder.toPreorder
local instance (priority:=4000) bLE : LE B := lB.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) bLT : LT B := lB.toPartialOrder.toPreorder.toLT
variable [IsStrictOrderedRing B] {s:Set I} {f:I→A} {g:I→B}
theorem monoOnPowRightZero (hg:∀ i∈s,0≤g i) (h:MonovaryOn f g s) (n:Nat) : MonovaryOn f (fun i=>g i^n) s :=
  fun i hi j hj hij=>h hi hj (reflectPowNN (hg i hi) (hg j hj) hij)
theorem antiOnPowRightZero (hg:∀ i∈s,0≤g i) (h:AntivaryOn f g s) (n:Nat) : AntivaryOn f (fun i=>g i^n) s :=
  fun i hi j hj hij=>h hi hj (reflectPowNN (hg i hi) (hg j hj) hij)
theorem monoPowRightZero (hg:∀ i,0≤g i) (h:Monovary f g) (n:Nat) : Monovary f (fun i=>g i^n) :=
  fun i j hij=>h (reflectPowNN (hg i) (hg j) hij)
theorem antiPowRightZero (hg:∀ i,0≤g i) (h:Antivary f g) (n:Nat) : Antivary f (fun i=>g i^n) :=
  fun i j hij=>h (reflectPowNN (hg i) (hg j) hij)
end SemiringRight
end Peanlib.CloudFiniteVary
