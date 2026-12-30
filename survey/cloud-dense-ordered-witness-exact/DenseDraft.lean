import CompareTagExact
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
namespace Peanlib.CloudDense
open Peanlib.CompareTagExact
universe u
set_option linter.unusedSectionVars false
variable {A:Type u} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
private theorem leOrGT (a b:A) : a≤b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h).le
  | eq=>exact Or.inl (le_of_eq ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr ((cmpGtIffCF a b).mp h)
section Mul
variable [DenselyOrdered A] [Monoid A] [ExistsMulOfLE A] [MulLeftReflectLT A] {a b:A}
theorem leOfForallMulLE (h:∀ ε:A, 1<ε → a≤b*ε) : a≤b := by
  obtain e|e:=leOrGT a b
  · exact e
  · obtain ⟨x,hbx,hxa⟩ := exists_between e
    obtain ⟨ε,hx⟩ := ExistsMulOfLE.exists_mul_of_le hbx.le
    have hb : b < b*ε := hx ▸ hbx
    have hb' : b*1 < b*ε := (mul_one b).symm ▸ hb
    have hε : 1 < ε := ContravariantClass.elim (μ:=fun x y:A=>x*y) (r:=(·<·)) b hb'
    exact False.elim (not_le_of_gt hxa (hx.symm ▸ h ε hε))
theorem leOfForallMulLT (h:∀ ε:A, 1<ε → a<b*ε) : a≤b :=
  leOfForallMulLE fun ε he => (h ε he).le
private theorem mulStrict [MulLeftStrictMono A] (a:A) {x y:A} (h:x<y) : a*x<a*y :=
  CovariantClass.elim (μ:=fun x y:A=>x*y) (r:=(·<·)) a h
theorem leIffForallMulLT [MulLeftStrictMono A] : a≤b↔∀ ε:A, 1<ε → a<b*ε :=
  ⟨fun h ε he => by
    have hs := mulStrict b he
    rw [mul_one] at hs
    exact lt_of_le_of_lt h hs, leOfForallMulLT⟩
theorem leIffForallMulLE [MulLeftStrictMono A] : a≤b↔∀ ε:A, 1<ε → a≤b*ε :=
  ⟨fun h ε he => ((leIffForallMulLT.mp h) ε he).le,leOfForallMulLE⟩
end Mul
section Add
variable [DenselyOrdered A] [AddMonoid A] [ExistsAddOfLE A] [AddLeftReflectLT A] {a b:A}
theorem leOfForallAddLE (h:∀ ε:A, 0<ε → a≤b+ε) : a≤b := by
  obtain e|e:=leOrGT a b
  · exact e
  · obtain ⟨x,hbx,hxa⟩ := exists_between e
    obtain ⟨ε,hx⟩ := ExistsAddOfLE.exists_add_of_le hbx.le
    have hb : b < b+ε := hx ▸ hbx
    have hb' : b+0 < b+ε := (add_zero b).symm ▸ hb
    have hε : 0 < ε := ContravariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·<·)) b hb'
    exact False.elim (not_le_of_gt hxa (hx.symm ▸ h ε hε))
theorem leOfForallAddLT (h:∀ ε:A, 0<ε → a<b+ε) : a≤b :=
  leOfForallAddLE fun ε he => (h ε he).le
private theorem addStrict [AddLeftStrictMono A] (a:A) {x y:A} (h:x<y) : a+x<a+y :=
  CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·<·)) a h
theorem leIffForallAddLT [AddLeftStrictMono A] : a≤b↔∀ ε:A, 0<ε → a<b+ε :=
  ⟨fun h ε he => by
    have hs := addStrict b he
    rw [add_zero] at hs
    exact lt_of_le_of_lt h hs, leOfForallAddLT⟩
theorem leIffForallAddLE [AddLeftStrictMono A] : a≤b↔∀ ε:A, 0<ε → a≤b+ε :=
  ⟨fun h ε he => ((leIffForallAddLT.mp h) ε he).le,leOfForallAddLE⟩
end Add
end Peanlib.CloudDense
