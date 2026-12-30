import CompareTagExact
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
namespace Peanlib.CloudOrderedMin
open Peanlib.CompareTagExact
universe u v
set_option linter.unusedSectionVars false
variable {A:Type u} {B:Type v} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=3000) suppliedMin : Min A := l.toMin
local instance (priority:=3000) suppliedMax : Max A := l.toMax
private theorem tri (a b:A) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
private theorem totalPA (a b:A) : a≤b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h.le
private theorem ltOrGE (a b:A) : a<b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h
  · exact Or.inr (le_of_eq h.symm)
  · exact Or.inr h.le
private theorem leOrGT (a b:A) : a≤b∨b<a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h
private theorem minL {a b:A} (h:a≤b) : min a b=a := by rw [l.min_def,if_pos h]
private theorem minR {a b:A} (h:b≤a) : min a b=b := by
  by_cases h':a≤b
  · exact (minL h').trans (le_antisymm h' h)
  · rw [l.min_def,if_neg h']
private theorem maxR {a b:A} (h:a≤b) : max a b=b := by rw [l.max_def,if_pos h]
private theorem maxL {a b:A} (h:b≤a) : max a b=a := by
  by_cases h':a≤b
  · exact (maxR h').trans (le_antisymm h h')
  · rw [l.max_def,if_neg h']
private theorem mapMin (g:A→A) (h:Monotone g) (a b:A) : min (g a) (g b)=g (min a b) := by
  obtain e|e:=totalPA a b
  · rw [minL e,minL (h e)]
  · rw [minR e,minR (h e)]
private theorem mapMax (g:A→A) (h:Monotone g) (a b:A) : max (g a) (g b)=g (max a b) := by
  obtain e|e:=totalPA a b
  · rw [maxR e,maxR (h e)]
  · rw [maxL e,maxL (h e)]
private theorem minLeL (a b:A) : min a b≤a := by
  obtain e|e:=totalPA a b
  · rw [minL e]
  · rw [minR e];exact e
private theorem minLeR (a b:A) : min a b≤b := by
  obtain e|e:=totalPA a b
  · rw [minL e];exact e
  · rw [minR e]
private theorem maxLe {a b c:A} (h:a≤c) (k:b≤c) : max a b≤c := by
  obtain e|e:=totalPA a b
  · rw [maxR e];exact k
  · rw [maxL e];exact h
section Comm
variable [CommSemigroup B]
theorem fnMinMulMax (f:A→B) (a b:A) : f (min a b)*f (max a b)=f a*f b := by
  obtain e|e:=totalPA a b
  · rw [minL e,maxR e]
  · rw [minR e,maxL e];exact mul_comm _ _
theorem fnMaxMulMin (f:A→B) (a b:A) : f (max a b)*f (min a b)=f a*f b := by
  obtain e|e:=totalPA a b
  · rw [minL e,maxR e];exact mul_comm _ _
  · rw [minR e,maxL e]
end Comm
section CommSelf
variable [CommSemigroup A]
theorem minMulMax (a b:A) : min a b*max a b=a*b := fnMinMulMax id a b
theorem maxMulMin (a b:A) : max a b*min a b=a*b := fnMaxMulMin id a b
end CommSelf
section Mul
variable [Mul A]
private theorem leftMono [MulLeftMono A] (a:A) {b c:A} (h:b≤c) : a*b≤a*c := CovariantClass.elim (μ:=fun x y:A=>x*y) (r:=(·≤·)) a h
private theorem rightMono [MulRightMono A] (a:A) {b c:A} (h:b≤c) : b*a≤c*a := CovariantClass.elim (μ:=fun x y:A=>y*x) (r:=(·≤·)) a h
private theorem leftStrict [MulLeftStrictMono A] (a:A) {b c:A} (h:b<c) : a*b<a*c := CovariantClass.elim (μ:=fun x y:A=>x*y) (r:=(·<·)) a h
private theorem rightStrict [MulRightStrictMono A] (a:A) {b c:A} (h:b<c) : b*a<c*a := CovariantClass.elim (μ:=fun x y:A=>y*x) (r:=(·<·)) a h
theorem minMulLeft [MulLeftMono A] (a b c:A) : min (a*b) (a*c)=a*min b c := mapMin (fun x=>a*x) (fun _ _=>leftMono a) b c
theorem maxMulLeft [MulLeftMono A] (a b c:A) : max (a*b) (a*c)=a*max b c := mapMax (fun x=>a*x) (fun _ _=>leftMono a) b c
theorem minMulRight [MulRightMono A] (a b c:A) : min (a*c) (b*c)=min a b*c := mapMin (fun x=>x*c) (fun _ _=>rightMono c) a b
theorem maxMulRight [MulRightMono A] (a b c:A) : max (a*c) (b*c)=max a b*c := mapMax (fun x=>x*c) (fun _ _=>rightMono c) a b
theorem ltOrLtMulLT [MulLeftMono A] [MulRightMono A] {a₁ a₂ b₁ b₂:A} (h:a₁*b₁<a₂*b₂) : a₁<a₂∨b₁<b₂ := by
  obtain e|e:=ltOrGE a₁ a₂
  · exact Or.inl e
  · obtain f|f:=ltOrGE b₁ b₂
    · exact Or.inr f
    · exact False.elim (not_le_of_gt h (le_trans (rightMono b₂ e) (leftMono a₁ f)))
theorem leOrLtMulLE [MulLeftMono A] [MulRightStrictMono A] {a₁ a₂ b₁ b₂:A} (h:a₁*b₁≤a₂*b₂) : a₁≤a₂∨b₁<b₂ := by
  obtain e|e:=leOrGT a₁ a₂
  · exact Or.inl e
  · obtain f|f:=ltOrGE b₁ b₂
    · exact Or.inr f
    · exact False.elim (not_le_of_gt (lt_of_lt_of_le (rightStrict b₂ e) (leftMono a₁ f)) h)
theorem ltOrLeMulLE [MulLeftStrictMono A] [MulRightMono A] {a₁ a₂ b₁ b₂:A} (h:a₁*b₁≤a₂*b₂) : a₁<a₂∨b₁≤b₂ := by
  obtain e|e:=ltOrGE a₁ a₂
  · exact Or.inl e
  · obtain f|f:=leOrGT b₁ b₂
    · exact Or.inr f
    · exact False.elim (not_le_of_gt (lt_of_le_of_lt (rightMono b₂ e) (leftStrict a₁ f)) h)
theorem leOrLeMulLE [MulLeftStrictMono A] [MulRightStrictMono A] {a₁ a₂ b₁ b₂:A} (h:a₁*b₁≤a₂*b₂) : a₁≤a₂∨b₁≤b₂ := by
  obtain e|e:=leOrGT a₁ a₂
  · exact Or.inl e
  · obtain f|f:=leOrGT b₁ b₂
    · exact Or.inr f
    · exact False.elim (not_le_of_gt (lt_trans (rightStrict b₂ e) (leftStrict a₁ f)) h)
theorem mulLTiff [MulLeftMono A] [MulRightMono A] [MulLeftStrictMono A] [MulRightStrictMono A] {a₁ a₂ b₁ b₂:A} (ha:a₁≤a₂) (hb:b₁≤b₂) : a₁*b₁<a₂*b₂↔a₁<a₂∨b₁<b₂ := by
  constructor
  · exact ltOrLtMulLT
  · intro h; obtain e|e:=h
    · exact lt_of_lt_of_le (rightStrict b₁ e) (leftMono a₂ hb)
    · exact lt_of_le_of_lt (rightMono b₁ ha) (leftStrict a₂ e)
end Mul
section One
variable [MulOneClass A]
theorem minLeMulRight [MulLeftMono A] {a b:A} (hb:1≤b) : min a b≤a*b :=
  le_trans (minLeL a b) (le_trans (le_of_eq (mul_one a).symm) (leftMono a hb))
theorem minLeMulLeft [MulRightMono A] {a b:A} (ha:1≤a) : min a b≤a*b :=
  le_trans (minLeR a b) (le_trans (le_of_eq (one_mul b).symm) (rightMono b ha))
theorem maxLeMul [MulLeftMono A] [MulRightMono A] {a b:A} (ha:1≤a) (hb:1≤b) : max a b≤a*b :=
  maxLe (le_trans (le_of_eq (mul_one a).symm) (leftMono a hb)) (le_trans (le_of_eq (one_mul b).symm) (rightMono b ha))
end One
section Comm
variable [AddCommSemigroup B]
theorem fnMinAddMax (f:A→B) (a b:A) : f (min a b)+f (max a b)=f a+f b := by
  obtain e|e:=totalPA a b
  · rw [minL e,maxR e]
  · rw [minR e,maxL e];exact add_comm _ _
theorem fnMaxAddMin (f:A→B) (a b:A) : f (max a b)+f (min a b)=f a+f b := by
  obtain e|e:=totalPA a b
  · rw [minL e,maxR e];exact add_comm _ _
  · rw [minR e,maxL e]
end Comm
section CommSelf
variable [AddCommSemigroup A]
theorem minAddMax (a b:A) : min a b+max a b=a+b := fnMinAddMax id a b
theorem maxAddMin (a b:A) : max a b+min a b=a+b := fnMaxAddMin id a b
end CommSelf
section Add
variable [Add A]
private theorem leftAddMono [AddLeftMono A] (a:A) {b c:A} (h:b≤c) : a+b≤a+c := CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·≤·)) a h
private theorem rightAddMono [AddRightMono A] (a:A) {b c:A} (h:b≤c) : b+a≤c+a := CovariantClass.elim (μ:=fun x y:A=>y+x) (r:=(·≤·)) a h
private theorem leftAddStrict [AddLeftStrictMono A] (a:A) {b c:A} (h:b<c) : a+b<a+c := CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·<·)) a h
private theorem rightAddStrict [AddRightStrictMono A] (a:A) {b c:A} (h:b<c) : b+a<c+a := CovariantClass.elim (μ:=fun x y:A=>y+x) (r:=(·<·)) a h
theorem minAddLeft [AddLeftMono A] (a b c:A) : min (a+b) (a+c)=a+min b c := mapMin (fun x=>a+x) (fun _ _=>leftAddMono a) b c
theorem maxAddLeft [AddLeftMono A] (a b c:A) : max (a+b) (a+c)=a+max b c := mapMax (fun x=>a+x) (fun _ _=>leftAddMono a) b c
theorem minAddRight [AddRightMono A] (a b c:A) : min (a+c) (b+c)=min a b+c := mapMin (fun x=>x+c) (fun _ _=>rightAddMono c) a b
theorem maxAddRight [AddRightMono A] (a b c:A) : max (a+c) (b+c)=max a b+c := mapMax (fun x=>x+c) (fun _ _=>rightAddMono c) a b
theorem ltOrLtAddLT [AddLeftMono A] [AddRightMono A] {a₁ a₂ b₁ b₂:A} (h:a₁+b₁<a₂+b₂) : a₁<a₂∨b₁<b₂ := by
  obtain e|e:=ltOrGE a₁ a₂
  · exact Or.inl e
  · obtain f|f:=ltOrGE b₁ b₂
    · exact Or.inr f
    · exact False.elim (not_le_of_gt h (le_trans (rightAddMono b₂ e) (leftAddMono a₁ f)))
theorem leOrLtAddLE [AddLeftMono A] [AddRightStrictMono A] {a₁ a₂ b₁ b₂:A} (h:a₁+b₁≤a₂+b₂) : a₁≤a₂∨b₁<b₂ := by
  obtain e|e:=leOrGT a₁ a₂
  · exact Or.inl e
  · obtain f|f:=ltOrGE b₁ b₂
    · exact Or.inr f
    · exact False.elim (not_le_of_gt (lt_of_lt_of_le (rightAddStrict b₂ e) (leftAddMono a₁ f)) h)
theorem ltOrLeAddLE [AddLeftStrictMono A] [AddRightMono A] {a₁ a₂ b₁ b₂:A} (h:a₁+b₁≤a₂+b₂) : a₁<a₂∨b₁≤b₂ := by
  obtain e|e:=ltOrGE a₁ a₂
  · exact Or.inl e
  · obtain f|f:=leOrGT b₁ b₂
    · exact Or.inr f
    · exact False.elim (not_le_of_gt (lt_of_le_of_lt (rightAddMono b₂ e) (leftAddStrict a₁ f)) h)
theorem leOrLeAddLE [AddLeftStrictMono A] [AddRightStrictMono A] {a₁ a₂ b₁ b₂:A} (h:a₁+b₁≤a₂+b₂) : a₁≤a₂∨b₁≤b₂ := by
  obtain e|e:=leOrGT a₁ a₂
  · exact Or.inl e
  · obtain f|f:=leOrGT b₁ b₂
    · exact Or.inr f
    · exact False.elim (not_le_of_gt (lt_trans (rightAddStrict b₂ e) (leftAddStrict a₁ f)) h)
theorem addLTiff [AddLeftMono A] [AddRightMono A] [AddLeftStrictMono A] [AddRightStrictMono A] {a₁ a₂ b₁ b₂:A} (ha:a₁≤a₂) (hb:b₁≤b₂) : a₁+b₁<a₂+b₂↔a₁<a₂∨b₁<b₂ := by
  constructor
  · exact ltOrLtAddLT
  · intro h; obtain e|e:=h
    · exact lt_of_lt_of_le (rightAddStrict b₁ e) (leftAddMono a₂ hb)
    · exact lt_of_le_of_lt (rightAddMono b₁ ha) (leftAddStrict a₂ e)
end Add
section Zero
variable [AddZeroClass A]
theorem minLeAddRight [AddLeftMono A] {a b:A} (hb:0≤b) : min a b≤a+b :=
  le_trans (minLeL a b) (le_trans (le_of_eq (add_zero a).symm) (leftAddMono a hb))
theorem minLeAddLeft [AddRightMono A] {a b:A} (ha:0≤a) : min a b≤a+b :=
  le_trans (minLeR a b) (le_trans (le_of_eq (zero_add b).symm) (rightAddMono b ha))
theorem maxLeAdd [AddLeftMono A] [AddRightMono A] {a b:A} (ha:0≤a) (hb:0≤b) : max a b≤a+b :=
  maxLe (le_trans (le_of_eq (add_zero a).symm) (leftAddMono a hb)) (le_trans (le_of_eq (zero_add b).symm) (rightAddMono b ha))
end Zero
end Peanlib.CloudOrderedMin
