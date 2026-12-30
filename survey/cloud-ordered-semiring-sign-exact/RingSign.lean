import CompareTagExact
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
namespace Peanlib.CloudRingSign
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
private theorem tagMap (f:A→A) (hf:StrictMono f) (a b:A) : cmp (f a) (f b)=cmp a b := by
  cases h:cmp a b with
  | lt=>exact (cmpLtIffCF _ _).mpr (hf ((cmpLtIffCF a b).mp h))
  | eq=>exact (cmpEqIffCF _ _).mpr (congrArg f ((cmpEqIffCF a b).mp h))
  | gt=>exact (cmpGtIffCF _ _).mpr (hf ((cmpGtIffCF a b).mp h))
private theorem tagAnti (f:A→A) (hf:StrictAnti f) (a b:A) : cmp (f a) (f b)=cmp b a := by
  cases h:cmp b a with
  | lt=>exact (cmpLtIffCF _ _).mpr (hf ((cmpLtIffCF b a).mp h))
  | eq=>exact (cmpEqIffCF _ _).mpr (congrArg f ((cmpEqIffCF b a).mp h).symm)
  | gt=>exact (cmpGtIffCF _ _).mpr (hf ((cmpGtIffCF b a).mp h))
section Semiring
private theorem posLeft {A:Type u} [Semiring A] [l:LinearOrder A] [PosMulStrictMono A] {a b c:A} (ha:0<a) (h:b<c) : a*b<a*c := mul_lt_mul_of_pos_left h ha
private theorem posRight {A:Type u} [Semiring A] [l:LinearOrder A] [MulPosStrictMono A] {a b c:A} (ha:0<a) (h:b<c) : b*a<c*a := mul_lt_mul_of_pos_right h ha
private theorem weakLeft {A:Type u} [Semiring A] [l:LinearOrder A] [PosMulMono A] {a b c:A} (ha:0≤a) (h:b≤c) : a*b≤a*c := mul_le_mul_of_nonneg_left h ha
private theorem weakRight {A:Type u} [Semiring A] [l:LinearOrder A] [MulPosMono A] {a b c:A} (ha:0≤a) (h:b≤c) : b*a≤c*a := mul_le_mul_of_nonneg_right h ha
private theorem mulNegL {A:Type u} [Semiring A] [l:LinearOrder A] [PosMulStrictMono A] {a b:A} (ha:0<a) (hb:b<0) : a*b<0 := by
  have h:=posLeft ha hb
  rwa [mul_zero] at h
private theorem mulNegR {A:Type u} [Semiring A] [l:LinearOrder A] [MulPosStrictMono A] {a b:A} (ha:a<0) (hb:0<b) : a*b<0 := by
  have h:=posRight hb ha
  rwa [zero_mul] at h
private theorem mulPosL {A:Type u} [Semiring A] [l:LinearOrder A] [PosMulStrictMono A] {a b:A} (ha:0<a) (hb:0<b) : 0<a*b := by
  have h:=posLeft ha hb
  rwa [mul_zero] at h
private theorem mulPosR {A:Type u} [Semiring A] [l:LinearOrder A] [MulPosStrictMono A] {a b:A} (ha:0<a) (hb:0<b) : 0<a*b := by
  have h:=posRight hb ha
  rwa [zero_mul] at h
theorem sameSign {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [MulPosStrictMono A] [PosMulStrictMono A] (h:0≤a*b) : 0≤a∧0≤b∨a≤0∧b≤0 := by
  obtain e|e|e:=tri a 0
  · obtain q|q:=leOrGT b 0
    · exact Or.inr ⟨e.le,q⟩
    · exact False.elim (not_le_of_gt (mulNegR e q) h)
  · subst a
    obtain q|q:=totalPA 0 b
    · exact Or.inl ⟨le_rfl,q⟩
    · exact Or.inr ⟨le_rfl,q⟩
  · obtain q|q:=leOrGT 0 b
    · exact Or.inl ⟨e.le,q⟩
    · exact False.elim (not_le_of_gt (mulNegL e q) h)
theorem nonnegLeft {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [MulPosStrictMono A] (h:0≤a*b) (hb:0<b) : 0≤a := by
  obtain e|e:=leOrGT 0 a
  · exact e
  · exact False.elim (not_le_of_gt (mulNegR e hb) h)
theorem nonnegRight {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [PosMulStrictMono A] (h:0≤a*b) (ha:0<a) : 0≤b := by
  obtain e|e:=leOrGT 0 b
  · exact e
  · exact False.elim (not_le_of_gt (mulNegL ha e) h)
theorem nonposLeft {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [PosMulStrictMono A] (h:a*b≤0) (hb:0<b) : a≤0 := by
  obtain e|e:=leOrGT a 0
  · exact e
  · exact False.elim (not_le_of_gt (mulPosL e hb) h)
theorem nonposRight {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [PosMulStrictMono A] (h:a*b≤0) (ha:0<a) : b≤0 := by
  obtain e|e:=leOrGT b 0
  · exact e
  · exact False.elim (not_le_of_gt (mulPosL ha e) h)
theorem mulNonnegIffL {A:Type u} [Semiring A] [l:LinearOrder A] {b c:A} [PosMulStrictMono A] (h:0<c) : 0≤c*b↔0≤b := by
  constructor
  · intro e;exact nonnegRight e h
  · intro e;obtain q|q|q:=tri b 0
    · exact False.elim (not_le_of_gt q e)
    · subst b;rw [mul_zero]
    · exact (mulPosL h q).le
theorem mulNonnegIffR {A:Type u} [Semiring A] [l:LinearOrder A] {b c:A} [MulPosStrictMono A] (h:0<c) : 0≤b*c↔0≤b := by
  constructor
  · intro e;exact nonnegLeft e h
  · intro e;obtain q|q|q:=tri b 0
    · exact False.elim (not_le_of_gt q e)
    · subst b;rw [zero_mul]
    · exact (mulPosR q h).le
theorem mulNonnegPosL {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [PosMulStrictMono A] (h:0<a) : 0≤a*b↔0≤b := mulNonnegIffL h
theorem mulNonnegPosR {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [PosMulStrictMono A] [MulPosStrictMono A] (h:0<b) : 0≤a*b↔0≤a := mulNonnegIffR h
theorem nonposOfNonnegL {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [PosMulStrictMono A] (h:0≤a*b) (hb:b<0) : a≤0 := by
  obtain e|e:=leOrGT a 0
  · exact e
  · exact False.elim (not_le_of_gt (mulNegL e hb) h)
theorem nonposOfNonnegR {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [MulPosStrictMono A] (h:0≤a*b) (ha:a<0) : b≤0 := by
  obtain e|e:=leOrGT b 0
  · exact e
  · exact False.elim (not_le_of_gt (mulNegR ha e) h)
theorem cmpPosL {A:Type u} [Semiring A] [l:LinearOrder A] {a:A} [PosMulStrictMono A] (ha:0<a) (b c:A) : cmp (a*b) (a*c)=cmp b c := tagMap (fun x=>a*x) (fun _ _=>posLeft ha) b c
theorem cmpPosR {A:Type u} [Semiring A] [l:LinearOrder A] {a:A} [MulPosStrictMono A] (ha:0<a) (b c:A) : cmp (b*a) (c*a)=cmp b c := tagMap (fun x=>x*a) (fun _ _=>posRight ha) b c
theorem mulMaxNonneg {A:Type u} [Semiring A] [l:LinearOrder A] {a:A} [PosMulMono A] (b c:A) (ha:0≤a) : a*max b c=max (a*b) (a*c) := (mapMax (fun x=>a*x) (fun _ _=>weakLeft ha) b c).symm
theorem mulMinNonneg {A:Type u} [Semiring A] [l:LinearOrder A] {a:A} [PosMulMono A] (b c:A) (ha:0≤a) : a*min b c=min (a*b) (a*c) := (mapMin (fun x=>a*x) (fun _ _=>weakLeft ha) b c).symm
theorem maxMulNonneg {A:Type u} [Semiring A] [l:LinearOrder A] {c:A} [MulPosMono A] (a b:A) (hc:0≤c) : max a b*c=max (a*c) (b*c) := (mapMax (fun x=>x*c) (fun _ _=>weakRight hc) a b).symm
theorem minMulNonneg {A:Type u} [Semiring A] [l:LinearOrder A] {c:A} [MulPosMono A] (a b:A) (hc:0≤c) : min a b*c=min (a*c) (b*c) := (mapMin (fun x=>x*c) (fun _ _=>weakRight hc) a b).symm
private theorem sqStrict {A:Type u} [Semiring A] [l:LinearOrder A] [PosMulStrictMono A] [MulPosMono A] {a b:A} (ha:0≤a) (h:a<b) : a*a<b*b := by
  exact lt_of_le_of_lt (weakRight ha h.le) (posLeft (lt_of_le_of_lt ha h) h)
private theorem sqWeak {A:Type u} [Semiring A] [l:LinearOrder A] [PosMulStrictMono A] [MulPosMono A] {a b:A} (ha:0≤a) (h:a≤b) : a*a≤b*b := by
  obtain e|e|e:=tri a b
  · exact (sqStrict ha e).le
  · rw [e]
  · exact False.elim (not_le_of_gt e h)
theorem nonnegSqReflect {A:Type u} [Semiring A] [l:LinearOrder A] [PosMulStrictMono A] [MulPosMono A] {a b:A} (hb:0≤b) (h:a*a≤b*b) : a≤b := by
  obtain e|e:=leOrGT a b
  · exact e
  · exact False.elim (not_le_of_gt (sqStrict hb e) h)
theorem sqLeIff {A:Type u} [Semiring A] [l:LinearOrder A] [PosMulStrictMono A] [MulPosMono A] {a b:A} (h1:0≤a) (h2:0≤b) : a≤b↔a*a≤b*b := ⟨sqWeak h1,nonnegSqReflect h2⟩
theorem sqLtIff {A:Type u} [Semiring A] [l:LinearOrder A] [PosMulStrictMono A] [MulPosMono A] {a b:A} (h1:0≤a) (h2:0≤b) : a<b↔a*a<b*b := by
  constructor
  · exact sqStrict h1
  · intro h;obtain e|e:=ltOrGE a b
    · exact e
    · exact False.elim (not_le_of_gt h (sqWeak h2 e))
theorem sqInj {A:Type u} [Semiring A] [l:LinearOrder A] [PosMulStrictMono A] [MulPosMono A] {a b:A} (h1:0≤a) (h2:0≤b) : a*a=b*b↔a=b := by
  constructor
  · intro h;obtain e|e|e:=tri a b
    · exact False.elim ((sqStrict h1 e).ne h)
    · exact e
    · exact False.elim ((sqStrict h2 e).ne h.symm)
  · intro e;rw [e]
theorem signPow {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [PosMulStrictMono A] (h:∀n:Nat,0≤a*b^n) : a=0∨0<a∧0≤b := by
  have H:=h 0;rw [pow_zero,mul_one] at H
  obtain e|e|e:=tri a 0
  · exact False.elim (not_le_of_gt e H)
  · exact Or.inl e
  · have J:=h 1;rw [pow_one] at J
    exact Or.inr ⟨e,nonnegRight J e⟩
end Semiring
end Peanlib.CloudRingSign
