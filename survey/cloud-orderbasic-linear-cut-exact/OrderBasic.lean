import CompareTagExact
import Mathlib.Order.Basic
namespace Peanlib.CloudOrderBasic
open Peanlib.CompareTagExact
universe u v
variable {A:Type u} {B:Type v}
section
variable [l:LinearOrder A] {a b:A}
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=3000) suppliedMin : Min A := l.toMin
local instance (priority:=3000) suppliedMax : Max A := l.toMax
private theorem tri (x y:A) : x<y∨x=y∨y<x := by
  cases h:cmp x y with
  | lt=>exact Or.inl ((cmpLtIffCF x y).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF x y).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF x y).mp h))
private theorem totalPA (x y:A) : x≤y∨y≤x := by
  obtain h|h|h:=tri x y
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h.le
private theorem leOfNotGt {x y:A} (h:¬y<x) : x≤y := by
  obtain h'|h'|h':=tri x y
  · exact h'.le
  · exact le_of_eq h'
  · exact False.elim (h h')
private theorem ltOfNotGe {x y:A} (h:¬y≤x) : x<y := by
  obtain h'|h'|h':=tri x y
  · exact h'
  · exact False.elim (h (le_of_eq h'.symm))
  · exact False.elim (h h'.le)
theorem gtOrLe (h:a≤b) (c:A) : a<c∨c≤b := by
  obtain e|e|e:=tri a c
  · exact Or.inl e
  · exact Or.inr (le_trans (le_of_eq e.symm) h)
  · exact Or.inr (le_trans e.le h)
theorem geOrLt (h:a≤b) (c:A) : a≤c∨c<b := by
  obtain e|e|e:=tri a c
  · exact Or.inl e.le
  · exact Or.inl (le_of_eq e)
  · exact Or.inr (lt_of_lt_of_le e h)
theorem geOrLe (h:a≤b) (c:A) : a≤c∨c≤b := by
  obtain e|e:=gtOrLe h c
  · exact Or.inl e.le
  · exact Or.inr e
theorem gtOrLt (h:a<b) (c:A) : a<c∨c<b := by
  obtain e|e|e:=tri b c
  · exact Or.inl (lt_trans h e)
  · exact Or.inl (lt_of_lt_of_le h (le_of_eq e))
  · exact Or.inr e
theorem neLtOrGt (h:a≠b) : a<b∨b<a := by
  obtain e|e|e:=tri a b
  · exact Or.inl e
  · exact False.elim (h e)
  · exact Or.inr e
theorem ltOrLtIffNe : a<b∨b<a↔a≠b := ⟨fun h=>h.elim ne_of_lt (fun e=>Ne.symm (ne_of_lt e)),neLtOrGt⟩
theorem notLtIffEqOrLt : ¬a<b↔a=b∨b<a := by
  constructor
  · intro h
    obtain e|e|e:=tri a b
    · exact False.elim (h e)
    · exact Or.inl e
    · exact Or.inr e
  · intro h
    exact h.elim (fun e=>e ▸ lt_irrefl _) (fun e=>lt_asymm e)
theorem existsGe (a b:A) : ∃c,a≤c∧b≤c := by
  obtain e|e:=totalPA a b
  · exact ⟨b,e,le_rfl⟩
  · exact ⟨a,le_rfl,e⟩
theorem existsForallGeAnd {p q:A→Prop} : (∃i,∀j≥i,p j)→(∃i,∀j≥i,q j)→∃i,∀j≥i,p j∧q j := by
  intro ⟨x,h⟩ ⟨y,k⟩
  obtain ⟨z,hz,kz⟩:=existsGe x y
  exact ⟨z,fun j hj=>⟨h j (le_trans hz hj),k j (le_trans kz hj)⟩⟩
theorem leForallLt (H:∀c,c<a→c<b) : a≤b := leOfNotGt (fun h=>lt_irrefl b (H b h))
theorem forallLtIffLe : (∀⦃c⦄,c<a→c<b)↔a≤b := ⟨fun h=>leForallLt (fun _ hc=>h hc),fun h _ e=>lt_of_lt_of_le e h⟩
theorem leForallLtNe (H:∀c<a,c≠b) : a≤b := leOfNotGt (fun h=>H b h rfl)
theorem ltForallLeNe (H:∀c≤a,c≠b) : a<b := ltOfNotGe (fun h=>H b h rfl)
theorem forallLtNeIffLe : (∀c<a,c≠b)↔a≤b := ⟨leForallLtNe,fun h _ e=>ne_of_lt (lt_of_lt_of_le e h)⟩
theorem forallLeNeIffLt : (∀c≤a,c≠b)↔a<b := ⟨ltForallLeNe,fun h _ e=>ne_of_lt (lt_of_le_of_lt e h)⟩
theorem eqForallLtIff (h:∀c,c<a↔c<b) : a=b := le_antisymm (leForallLt fun c=>(h c).mp) (leForallLt fun c=>(h c).mpr)
theorem eqIffEqOfLtGt {x y x' y':A} (ltc:x<y↔x'<y') (gtc:y<x↔y'<x') : x=y↔x'=y' := by
  constructor
  · intro h
    obtain z|z|z:=tri x' y'
    · exact False.elim (ne_of_lt (ltc.mpr z) h)
    · exact z
    · exact False.elim (ne_of_lt (gtc.mpr z) h.symm)
  · intro h
    obtain z|z|z:=tri x y
    · exact False.elim (ne_of_lt (ltc.mp z) h)
    · exact z
    · exact False.elim (ne_of_lt (gtc.mp z) h.symm)
private theorem minL {x y:A} (h:x≤y) : min x y=x := by rw [l.min_def,if_pos h]
private theorem minR {x y:A} (h:y≤x) : min x y=y := by
  by_cases e:x≤y
  · exact (minL e).trans (le_antisymm e h)
  · rw [l.min_def,if_neg e]
private theorem maxR {x y:A} (h:x≤y) : max x y=y := by rw [l.max_def,if_pos h]
private theorem maxL {x y:A} (h:y≤x) : max x y=x := by
  by_cases e:x≤y
  · exact (maxR e).trans (le_antisymm h e)
  · rw [l.max_def,if_neg e]
theorem minRec {p:A→Prop} (ha:a≤b→p a) (hb:b≤a→p b) : p (min a b) := by
  obtain e|e:=totalPA a b
  · rw [minL e];exact ha e
  · rw [minR e];exact hb e
theorem minRecP (p:A→Prop) (ha:p a) (hb:p b) : p (min a b) := minRec (fun _=>ha) (fun _=>hb)
theorem maxRec {p:A→Prop} (ha:b≤a→p a) (hb:a≤b→p b) : p (max a b) := by
  obtain e|e:=totalPA a b
  · rw [maxR e];exact hb e
  · rw [maxL e];exact ha e
theorem maxRecP (p:A→Prop) (ha:p a) (hb:p b) : p (max a b) := maxRec (fun _=>ha) (fun _=>hb)
theorem minDefLt (a b:A) : min a b=if a<b then a else b := by
  obtain e|e|e:=tri a b
  · rw [minL e.le,if_pos e]
  · cases e; rw [minL le_rfl,if_neg (lt_irrefl _)]
  · rw [minR e.le,if_neg (lt_asymm e)]
theorem maxDefLt (a b:A) : max a b=if a<b then b else a := by
  obtain e|e|e:=tri a b
  · rw [maxR e.le,if_pos e]
  · cases e; rw [maxR le_rfl,if_neg (lt_irrefl _)]
  · rw [maxL e.le,if_neg (lt_asymm e)]
theorem leForallGtDense [DenselyOrdered A] (h:∀c,b<c→a≤c) : a≤b := by
  apply leOfNotGt
  intro e
  obtain ⟨x,hx,hz⟩:=exists_between e
  exact (not_le_of_gt hz) (h x hx)
theorem forallGtDenseIff [DenselyOrdered A] : (∀c,b<c→a≤c)↔a≤b := ⟨leForallGtDense,fun h _ e=>le_trans h e.le⟩
theorem eqLeForallLtDense [DenselyOrdered A] (h:b≤a) (k:∀c,b<c→a≤c) : a=b := le_antisymm (leForallGtDense k) h
end
end Peanlib.CloudOrderBasic
