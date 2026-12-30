import CompareTagExact
import Mathlib.Algebra.Order.GroupWithZero.Basic
namespace Peanlib.CloudZeroSign
open Peanlib.CompareTagExact
universe u
variable {A:Type u} [MulZeroClass A] {a b:A} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
private theorem tri (x y:A) : x<y∨x=y∨y<x := by
  cases h:cmp x y with
  | lt=>exact Or.inl ((cmpLtIffCF x y).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF x y).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF x y).mp h))
private theorem ltOfNotGe {x y:A} (h:¬y≤x) : x<y := by
  obtain e|e|e:=tri x y
  · exact e
  · exact False.elim (h (le_of_eq e.symm))
  · exact False.elim (h e.le)
private theorem weakNegPos [MulPosMono A] (ha:a≤0) (hb:0≤b) : a*b≤0 := by
  have h:=mul_le_mul_of_nonneg_right ha hb
  rwa [zero_mul] at h
private theorem weakPosNeg [PosMulMono A] (ha:0≤a) (hb:b≤0) : a*b≤0 := by
  have h:=mul_le_mul_of_nonneg_left hb ha
  rwa [mul_zero] at h
private theorem weakNonnegL [PosMulMono A] (ha:0≤a) (hb:0≤b) : 0≤a*b := by
  have h:=mul_le_mul_of_nonneg_left hb ha
  rwa [mul_zero] at h
private theorem weakNonnegR [MulPosMono A] (ha:0≤a) (hb:0≤b) : 0≤a*b := by
  have h:=mul_le_mul_of_nonneg_right ha hb
  rwa [zero_mul] at h
theorem signsOfMulPos [PosMulMono A] [MulPosMono A] (hab:0<a*b) : 0<a∧0<b∨a<0∧b<0 := by
  obtain h|h|h:=tri a 0
  · exact Or.inr ⟨h,ltOfNotGe (fun e=>not_lt_of_ge (weakNegPos h.le e) hab)⟩
  · subst a; rw [zero_mul] at hab;exact False.elim (lt_irrefl _ hab)
  · exact Or.inl ⟨h,ltOfNotGe (fun e=>not_lt_of_ge (weakPosNeg h.le e) hab)⟩
theorem negOfMulPosRight [PosMulMono A] [MulPosMono A] (h:0<a*b) (ha:a≤0) : b<0 := by
  obtain e|e:=signsOfMulPos h
  · exact False.elim (not_le_of_gt e.1 ha)
  · exact e.2
theorem negOfMulPosLeft [PosMulMono A] [MulPosMono A] (h:0<a*b) (ha:b≤0) : a<0 := by
  obtain e|e:=signsOfMulPos h
  · exact False.elim (not_le_of_gt e.2 ha)
  · exact e.1
theorem negIffNegOfMulPos [PosMulMono A] [MulPosMono A] (h:0<a*b) : a<0↔b<0 := ⟨fun e=>negOfMulPosRight h e.le,fun e=>negOfMulPosLeft h e.le⟩
theorem leftNegRight [PosMulMono A] (h:a*b<0) (ha:0≤a) : b<0 := ltOfNotGe (fun e=>not_lt_of_ge (weakNonnegL ha e) h)
theorem rightNegRight [MulPosMono A] (h:a*b<0) (ha:0≤a) : b<0 := ltOfNotGe (fun e=>not_lt_of_ge (weakNonnegR ha e) h)
theorem leftNegLeft [PosMulMono A] (h:a*b<0) (hb:0≤b) : a<0 := ltOfNotGe (fun e=>not_lt_of_ge (weakNonnegL e hb) h)
theorem rightNegLeft [MulPosMono A] (h:a*b<0) (hb:0≤b) : a<0 := ltOfNotGe (fun e=>not_lt_of_ge (weakNonnegR e hb) h)
end Peanlib.CloudZeroSign
