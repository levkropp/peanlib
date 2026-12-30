import CompareTagExact
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
namespace Peanlib.CloudSquare
open Peanlib.CompareTagExact
universe u
variable {M:Type u} [l:LinearOrder M]
local instance (priority:=3000) suppliedPartial : PartialOrder M := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder M := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE M := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT M := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE M := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT M := l.toDecidableLT
local instance (priority:=3000) suppliedMin : Min M := l.toMin
local instance (priority:=3000) suppliedMax : Max M := l.toMax
private theorem tri (a b:M) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
private theorem leOrGT (a b:M) : a≤b∨b<a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h
private theorem ltOrGE (a b:M) : a<b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h
  · exact Or.inr (le_of_eq h.symm)
  · exact Or.inr h.le
private theorem minLeL (a b:M) : min a b≤a := by
  change l.min a b ≤ a
  rw [l.min_def]
  split
  · exact le_refl _
  · exact (leOrGT a b).elim (fun h => False.elim (by contradiction)) (fun h=>h.le)
private theorem minLeR (a b:M) : min a b≤b := by
  change l.min a b ≤ b
  rw [l.min_def]
  split
  · assumption
  · exact le_refl _
private theorem leMaxL (a b:M) : a≤max a b := by
  change a ≤ l.max a b
  rw [l.max_def]
  split
  · assumption
  · exact le_refl _
private theorem leMaxR (a b:M) : b≤max a b := by
  change b ≤ l.max a b
  rw [l.max_def]
  split
  · exact le_refl _
  · exact (leOrGT a b).elim (fun h => False.elim (by contradiction)) (fun h=>h.le)
section Mul
theorem minLtMulSq {M:Type u} [Monoid M] [l:LinearOrder M] [MulLeftMono M] [MulRightMono M] {a b c:M} (h:a*b<c^2) : min a b<c := by
  obtain e|e:=ltOrGE a c
  · exact lt_of_le_of_lt (minLeL a b) e
  · obtain f|f:=ltOrGE b c
    · exact lt_of_le_of_lt (minLeR a b) f
    · have h₁:c*c≤a*c := CovariantClass.elim (μ:=fun x y:M=>y*x) (r:=(·≤·)) c e
      have h₂:a*c≤a*b := CovariantClass.elim (μ:=fun x y:M=>x*y) (r:=(·≤·)) a f
      rw [pow_two] at h
      exact False.elim (not_le_of_gt h (le_trans h₁ h₂))
theorem ltMaxSqMul {M:Type u} [Monoid M] [l:LinearOrder M] [MulLeftMono M] [MulRightMono M] {a b c:M} (h:a^2<b*c) : a<max b c := by
  obtain e|e:=ltOrGE a b
  · exact lt_of_lt_of_le e (leMaxL b c)
  · obtain f|f:=ltOrGE a c
    · exact lt_of_lt_of_le f (leMaxR b c)
    · have h₁:b*c≤a*c := CovariantClass.elim (μ:=fun x y:M=>y*x) (r:=(·≤·)) c e
      have h₂:a*c≤a*a := CovariantClass.elim (μ:=fun x y:M=>x*y) (r:=(·≤·)) a f
      rw [pow_two] at h
      exact False.elim (not_le_of_gt h (le_trans h₁ h₂))
theorem minLeMulSq {M:Type u} [Monoid M] [l:LinearOrder M] [MulLeftStrictMono M] [MulRightStrictMono M] {a b c:M} (h:a*b≤c^2) : min a b≤c := by
  obtain e|e:=leOrGT a c
  · exact le_trans (minLeL a b) e
  · obtain f|f:=leOrGT b c
    · exact le_trans (minLeR a b) f
    · have h₁:c*c<a*c := CovariantClass.elim (μ:=fun x y:M=>y*x) (r:=(·<·)) c e
      have h₂:a*c<a*b := CovariantClass.elim (μ:=fun x y:M=>x*y) (r:=(·<·)) a f
      rw [pow_two] at h
      exact False.elim (not_le_of_gt (lt_trans h₁ h₂) h)
theorem leMaxSqMul {M:Type u} [Monoid M] [l:LinearOrder M] [MulLeftStrictMono M] [MulRightStrictMono M] {a b c:M} (h:a^2≤b*c) : a≤max b c := by
  obtain e|e:=leOrGT a b
  · exact le_trans e (leMaxL b c)
  · obtain f|f:=leOrGT a c
    · exact le_trans f (leMaxR b c)
    · have h₁:b*c<a*c := CovariantClass.elim (μ:=fun x y:M=>y*x) (r:=(·<·)) c e
      have h₂:a*c<a*a := CovariantClass.elim (μ:=fun x y:M=>x*y) (r:=(·<·)) a f
      rw [pow_two] at h
      exact False.elim (not_le_of_gt (lt_trans h₁ h₂) h)
end Mul

section Add
theorem minLtAddTwo {M:Type u} [AddMonoid M] [l:LinearOrder M] [AddLeftMono M] [AddRightMono M] {a b c:M} (h:a+b<2 • c) : min a b<c := by
  obtain e|e:=ltOrGE a c
  · exact lt_of_le_of_lt (minLeL a b) e
  · obtain f|f:=ltOrGE b c
    · exact lt_of_le_of_lt (minLeR a b) f
    · have h₁:c+c≤a+c := CovariantClass.elim (μ:=fun x y:M=>y+x) (r:=(·≤·)) c e
      have h₂:a+c≤a+b := CovariantClass.elim (μ:=fun x y:M=>x+y) (r:=(·≤·)) a f
      rw [two_nsmul] at h
      exact False.elim (not_le_of_gt h (le_trans h₁ h₂))
theorem ltMaxTwoAdd {M:Type u} [AddMonoid M] [l:LinearOrder M] [AddLeftMono M] [AddRightMono M] {a b c:M} (h:2 • a<b+c) : a<max b c := by
  obtain e|e:=ltOrGE a b
  · exact lt_of_lt_of_le e (leMaxL b c)
  · obtain f|f:=ltOrGE a c
    · exact lt_of_lt_of_le f (leMaxR b c)
    · have h₁:b+c≤a+c := CovariantClass.elim (μ:=fun x y:M=>y+x) (r:=(·≤·)) c e
      have h₂:a+c≤a+a := CovariantClass.elim (μ:=fun x y:M=>x+y) (r:=(·≤·)) a f
      rw [two_nsmul] at h
      exact False.elim (not_le_of_gt h (le_trans h₁ h₂))
theorem minLeAddTwo {M:Type u} [AddMonoid M] [l:LinearOrder M] [AddLeftStrictMono M] [AddRightStrictMono M] {a b c:M} (h:a+b≤2 • c) : min a b≤c := by
  obtain e|e:=leOrGT a c
  · exact le_trans (minLeL a b) e
  · obtain f|f:=leOrGT b c
    · exact le_trans (minLeR a b) f
    · have h₁:c+c<a+c := CovariantClass.elim (μ:=fun x y:M=>y+x) (r:=(·<·)) c e
      have h₂:a+c<a+b := CovariantClass.elim (μ:=fun x y:M=>x+y) (r:=(·<·)) a f
      rw [two_nsmul] at h
      exact False.elim (not_le_of_gt (lt_trans h₁ h₂) h)
theorem leMaxTwoAdd {M:Type u} [AddMonoid M] [l:LinearOrder M] [AddLeftStrictMono M] [AddRightStrictMono M] {a b c:M} (h:2 • a≤b+c) : a≤max b c := by
  obtain e|e:=leOrGT a b
  · exact le_trans e (leMaxL b c)
  · obtain f|f:=leOrGT a c
    · exact le_trans f (leMaxR b c)
    · have h₁:b+c<a+c := CovariantClass.elim (μ:=fun x y:M=>y+x) (r:=(·<·)) c e
      have h₂:a+c<a+a := CovariantClass.elim (μ:=fun x y:M=>x+y) (r:=(·<·)) a f
      rw [two_nsmul] at h
      exact False.elim (not_le_of_gt (lt_trans h₁ h₂) h)
end Add
end Peanlib.CloudSquare
