import CompareTagExact
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
namespace Peanlib.CloudOrderedCore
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
private theorem leMaxL (a b:A) : a≤max a b := by
  obtain e|e:=totalPA a b
  · rw [maxR e];exact e
  · rw [maxL e]
private theorem leMaxR (a b:A) : b≤max a b := by
  obtain e|e:=totalPA a b
  · rw [maxR e]
  · rw [maxL e];exact e
private theorem leMin {a b c:A} (h:a≤b) (k:a≤c) : a≤min b c := by
  obtain e|e:=totalPA b c
  · rw [minL e];exact h
  · rw [minR e];exact k
private theorem tagMap (f:A→A) (hf:StrictMono f) (a b:A) : cmp (f a) (f b)=cmp a b := by
  cases h:cmp a b with
  | lt=>exact (cmpLtIffCF _ _).mpr (hf ((cmpLtIffCF a b).mp h))
  | eq=>exact (cmpEqIffCF _ _).mpr (congrArg f ((cmpEqIffCF a b).mp h))
  | gt=>exact (cmpGtIffCF _ _).mpr (hf ((cmpGtIffCF a b).mp h))
private theorem injStrict (f:A→A) (hf:StrictMono f) {a b:A} (h:f a=f b) : a=b := by
  obtain e|e|e:=tri a b
  · exact False.elim ((hf e).ne h)
  · exact e
  · exact False.elim ((hf e).ne h.symm)

section Mul
variable [Mul A]
private theorem leftMono [MulLeftMono A] (a:A) {b c:A} (h:b≤c) : a*b≤a*c := CovariantClass.elim (μ:=fun x y:A=>x*y) (r:=(·≤·)) a h
private theorem rightMono [MulRightMono A] (a:A) {b c:A} (h:b≤c) : b*a≤c*a := CovariantClass.elim (μ:=fun x y:A=>y*x) (r:=(·≤·)) a h
private theorem leftStrict [MulLeftStrictMono A] (a:A) {b c:A} (h:b<c) : a*b<a*c := CovariantClass.elim (μ:=fun x y:A=>x*y) (r:=(·<·)) a h
private theorem rightStrict [MulRightStrictMono A] (a:A) {b c:A} (h:b<c) : b*a<c*a := CovariantClass.elim (μ:=fun x y:A=>y*x) (r:=(·<·)) a h
end Mul
section ExactMul
theorem triMulEq {A:Type u} [Mul A] [l:LinearOrder A] {a b c d:A} [MulLeftStrictMono A] [MulRightStrictMono A] (h:a*b=c*d) : (a=c∧b=d)∨a<c∨b<d := by
  obtain e|e|e:=tri a c
  · exact Or.inr (Or.inl e)
  · subst c;exact Or.inl ⟨rfl,injStrict (fun x=>a*x) (fun _ _=>leftStrict a) h⟩
  · obtain q|q|q:=tri b d
    · exact Or.inr (Or.inr q)
    · subst d;exact False.elim ((rightStrict b e).ne h.symm)
    · exact False.elim ((lt_trans (rightStrict d e) (leftStrict a q)).ne h.symm)
theorem mulMax {A:Type u} [Mul A] [l:LinearOrder A] [MulLeftMono A] (a b c:A) : a*max b c=max (a*b) (a*c) := (mapMax (fun x=>a*x) (fun _ _=>leftMono a) b c).symm
theorem maxMul {A:Type u} [Mul A] [l:LinearOrder A] [MulRightMono A] (a b c:A) : max a b*c=max (a*c) (b*c) := (mapMax (fun x=>x*c) (fun _ _=>rightMono c) a b).symm
theorem mulMin {A:Type u} [Mul A] [l:LinearOrder A] [MulLeftMono A] (a b c:A) : a*min b c=min (a*b) (a*c) := (mapMin (fun x=>a*x) (fun _ _=>leftMono a) b c).symm
theorem minMul {A:Type u} [Mul A] [l:LinearOrder A] [MulRightMono A] (a b c:A) : min a b*c=min (a*c) (b*c) := (mapMin (fun x=>x*c) (fun _ _=>rightMono c) a b).symm
theorem minLtMaxMul {A:Type u} [Mul A] [l:LinearOrder A] {a b c d:A} [MulLeftMono A] [MulRightMono A] (h:a*b<c*d) : min a b<max c d := by
  obtain e|e:=ltOrGE (min a b) (max c d)
  · exact e
  · have h₁:c≤a := le_trans (leMaxL c d) (le_trans e (minLeL a b))
    have h₂:d≤b := le_trans (leMaxR c d) (le_trans e (minLeR a b))
    exact False.elim (not_le_of_gt h (le_trans (rightMono d h₁) (leftMono a h₂)))
theorem minLeMaxMulLeft {A:Type u} [Mul A] [l:LinearOrder A] {a b c d:A} [MulLeftStrictMono A] [MulRightMono A] (h:a*b≤c*d) : min a b≤max c d := by
  obtain e|e:=leOrGT (min a b) (max c d)
  · exact e
  · have h₁:c≤a := le_trans (leMaxL c d) (le_trans e.le (minLeL a b))
    have h₂:d<b := lt_of_le_of_lt (leMaxR c d) (lt_of_lt_of_le e (minLeR a b))
    exact False.elim (not_le_of_gt (lt_of_le_of_lt (rightMono d h₁) (leftStrict a h₂)) h)
theorem minLeMaxMulRight {A:Type u} [Mul A] [l:LinearOrder A] {a b c d:A} [MulLeftMono A] [MulRightStrictMono A] (h:a*b≤c*d) : min a b≤max c d := by
  obtain e|e:=leOrGT (min a b) (max c d)
  · exact e
  · have h₁:c<a := lt_of_le_of_lt (leMaxL c d) (lt_of_lt_of_le e (minLeL a b))
    have h₂:d≤b := le_trans (leMaxR c d) (le_trans e.le (minLeR a b))
    exact False.elim (not_le_of_gt (lt_of_lt_of_le (rightStrict d h₁) (leftMono a h₂)) h)
theorem minLeMaxMul {A:Type u} [Mul A] [l:LinearOrder A] {a b c d:A} [MulLeftStrictMono A] [MulRightStrictMono A] (h:a*b≤c*d) : min a b≤max c d := by
  obtain e|e:=leOrGT (min a b) (max c d)
  · exact e
  · have h₁:c<a := lt_of_le_of_lt (leMaxL c d) (lt_of_lt_of_le e (minLeL a b))
    have h₂:d<b := lt_of_le_of_lt (leMaxR c d) (lt_of_lt_of_le e (minLeR a b))
    exact False.elim (not_le_of_gt (lt_trans (rightStrict d h₁) (leftStrict a h₂)) h)
theorem leftCancelMul {A:Type u} [Mul A] [l:LinearOrder A] [MulLeftStrictMono A] : IsLeftCancelMul A where
  mul_left_cancel a _ _ h := injStrict (fun x=>a*x) (fun _ _=>leftStrict a) h
theorem rightCancelMul {A:Type u} [Mul A] [l:LinearOrder A] [MulRightStrictMono A] : IsRightCancelMul A where
  mul_right_cancel a _ _ h := injStrict (fun x=>x*a) (fun _ _=>rightStrict a) h
theorem maxMulMaxBound {A:Type u} [Mul A] [l:LinearOrder A] [MulLeftMono A] [MulRightMono A] {a b c d:A} : max (a*b) (c*d)≤max a c*max b d :=
  maxLe (le_trans (rightMono b (leMaxL a c)) (leftMono (max a c) (leMaxL b d))) (le_trans (rightMono d (leMaxR a c)) (leftMono (max a c) (leMaxR b d)))
theorem minMulMinBound {A:Type u} [Mul A] [l:LinearOrder A] [MulLeftMono A] [MulRightMono A] {a b c d:A} : min a c*min b d≤min (a*b) (c*d) :=
  leMin (le_trans (rightMono (min b d) (minLeL a c)) (leftMono a (minLeL b d))) (le_trans (rightMono (min b d) (minLeR a c)) (leftMono c (minLeR b d)))
theorem existsSquare {A:Type u} [MulOneClass A] [l:LinearOrder A] [MulLeftStrictMono A] (a:A) : ∃ b:A,b*b≤a := by
  obtain e|e:=ltOrGE a 1
  · have h:=leftStrict a e
    rw [mul_one] at h
    exact ⟨a,h.le⟩
  · refine ⟨1,?_⟩; rw [mul_one]; exact e
theorem cmpMulLeft {A:Type u} [Mul A] [l:LinearOrder A] [MulLeftStrictMono A] (a b c:A) : cmp (a*b) (a*c)=cmp b c := tagMap (fun x=>a*x) (fun _ _=>leftStrict a) b c
theorem cmpMulRight {A:Type u} [Mul A] [l:LinearOrder A] [MulRightStrictMono A] (a b c:A) : cmp (a*c) (b*c)=cmp a b := tagMap (fun x=>x*c) (fun _ _=>rightStrict c) a b
end ExactMul

section Add
variable [Add A]
private theorem leftAddMono [AddLeftMono A] (a:A) {b c:A} (h:b≤c) : a+b≤a+c := CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·≤·)) a h
private theorem rightAddMono [AddRightMono A] (a:A) {b c:A} (h:b≤c) : b+a≤c+a := CovariantClass.elim (μ:=fun x y:A=>y+x) (r:=(·≤·)) a h
private theorem leftAddStrict [AddLeftStrictMono A] (a:A) {b c:A} (h:b<c) : a+b<a+c := CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·<·)) a h
private theorem rightAddStrict [AddRightStrictMono A] (a:A) {b c:A} (h:b<c) : b+a<c+a := CovariantClass.elim (μ:=fun x y:A=>y+x) (r:=(·<·)) a h
end Add
section ExactAdd
theorem triAddEq {A:Type u} [Add A] [l:LinearOrder A] {a b c d:A} [AddLeftStrictMono A] [AddRightStrictMono A] (h:a+b=c+d) : (a=c∧b=d)∨a<c∨b<d := by
  obtain e|e|e:=tri a c
  · exact Or.inr (Or.inl e)
  · subst c;exact Or.inl ⟨rfl,injStrict (fun x=>a+x) (fun _ _=>leftAddStrict a) h⟩
  · obtain q|q|q:=tri b d
    · exact Or.inr (Or.inr q)
    · subst d;exact False.elim ((rightAddStrict b e).ne h.symm)
    · exact False.elim ((lt_trans (rightAddStrict d e) (leftAddStrict a q)).ne h.symm)
theorem addMax {A:Type u} [Add A] [l:LinearOrder A] [AddLeftMono A] (a b c:A) : a+max b c=max (a+b) (a+c) := (mapMax (fun x=>a+x) (fun _ _=>leftAddMono a) b c).symm
theorem maxAdd {A:Type u} [Add A] [l:LinearOrder A] [AddRightMono A] (a b c:A) : max a b+c=max (a+c) (b+c) := (mapMax (fun x=>x+c) (fun _ _=>rightAddMono c) a b).symm
theorem addMin {A:Type u} [Add A] [l:LinearOrder A] [AddLeftMono A] (a b c:A) : a+min b c=min (a+b) (a+c) := (mapMin (fun x=>a+x) (fun _ _=>leftAddMono a) b c).symm
theorem minAdd {A:Type u} [Add A] [l:LinearOrder A] [AddRightMono A] (a b c:A) : min a b+c=min (a+c) (b+c) := (mapMin (fun x=>x+c) (fun _ _=>rightAddMono c) a b).symm
theorem minLtMaxAdd {A:Type u} [Add A] [l:LinearOrder A] {a b c d:A} [AddLeftMono A] [AddRightMono A] (h:a+b<c+d) : min a b<max c d := by
  obtain e|e:=ltOrGE (min a b) (max c d)
  · exact e
  · have h₁:c≤a := le_trans (leMaxL c d) (le_trans e (minLeL a b))
    have h₂:d≤b := le_trans (leMaxR c d) (le_trans e (minLeR a b))
    exact False.elim (not_le_of_gt h (le_trans (rightAddMono d h₁) (leftAddMono a h₂)))
theorem minLeMaxAddLeft {A:Type u} [Add A] [l:LinearOrder A] {a b c d:A} [AddLeftStrictMono A] [AddRightMono A] (h:a+b≤c+d) : min a b≤max c d := by
  obtain e|e:=leOrGT (min a b) (max c d)
  · exact e
  · have h₁:c≤a := le_trans (leMaxL c d) (le_trans e.le (minLeL a b))
    have h₂:d<b := lt_of_le_of_lt (leMaxR c d) (lt_of_lt_of_le e (minLeR a b))
    exact False.elim (not_le_of_gt (lt_of_le_of_lt (rightAddMono d h₁) (leftAddStrict a h₂)) h)
theorem minLeMaxAddRight {A:Type u} [Add A] [l:LinearOrder A] {a b c d:A} [AddLeftMono A] [AddRightStrictMono A] (h:a+b≤c+d) : min a b≤max c d := by
  obtain e|e:=leOrGT (min a b) (max c d)
  · exact e
  · have h₁:c<a := lt_of_le_of_lt (leMaxL c d) (lt_of_lt_of_le e (minLeL a b))
    have h₂:d≤b := le_trans (leMaxR c d) (le_trans e.le (minLeR a b))
    exact False.elim (not_le_of_gt (lt_of_lt_of_le (rightAddStrict d h₁) (leftAddMono a h₂)) h)
theorem minLeMaxAdd {A:Type u} [Add A] [l:LinearOrder A] {a b c d:A} [AddLeftStrictMono A] [AddRightStrictMono A] (h:a+b≤c+d) : min a b≤max c d := by
  obtain e|e:=leOrGT (min a b) (max c d)
  · exact e
  · have h₁:c<a := lt_of_le_of_lt (leMaxL c d) (lt_of_lt_of_le e (minLeL a b))
    have h₂:d<b := lt_of_le_of_lt (leMaxR c d) (lt_of_lt_of_le e (minLeR a b))
    exact False.elim (not_le_of_gt (lt_trans (rightAddStrict d h₁) (leftAddStrict a h₂)) h)
theorem leftCancelAdd {A:Type u} [Add A] [l:LinearOrder A] [AddLeftStrictMono A] : IsLeftCancelAdd A where
  add_left_cancel a _ _ h := injStrict (fun x=>a+x) (fun _ _=>leftAddStrict a) h
theorem rightCancelAdd {A:Type u} [Add A] [l:LinearOrder A] [AddRightStrictMono A] : IsRightCancelAdd A where
  add_right_cancel a _ _ h := injStrict (fun x=>x+a) (fun _ _=>rightAddStrict a) h
end ExactAdd
end Peanlib.CloudOrderedCore
