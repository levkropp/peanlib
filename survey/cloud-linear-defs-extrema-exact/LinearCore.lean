import CompareTagExact
import Mathlib.Order.Defs.LinearOrder
namespace Peanlib.CloudLinearDefs
open Peanlib.CompareTagExact
universe u v
variable {A:Type u} [l:LinearOrder A] {a b c:A}
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=3000) suppliedMin : Min A := l.toMin
local instance (priority:=3000) suppliedMax : Max A := l.toMax
theorem tri (a b:A) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
theorem totalPA (a b:A) : a≤b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h.le
theorem leOfNotGe (h:¬a≤b) : b≤a := by
  obtain e|e:=totalPA a b
  · exact False.elim (h e)
  · exact e
theorem ltOfNotGe (h:¬b≤a) : a<b := by
  obtain e|e|e:=tri a b
  · exact e
  · exact False.elim (h (le_of_eq e.symm))
  · exact False.elim (h e.le)
theorem leOfNotGt (h:¬b<a) : a≤b := by
  obtain e|e|e:=tri a b
  · exact e.le
  · exact le_of_eq e
  · exact False.elim (h e)
theorem ltOrGe (a b:A) : a<b∨b≤a := by
  obtain e|e|e:=tri a b
  · exact Or.inl e
  · exact Or.inr (le_of_eq e.symm)
  · exact Or.inr e.le
theorem leOrGt (a b:A) : a≤b∨b<a := by
  obtain e|e|e:=tri a b
  · exact Or.inl e.le
  · exact Or.inl (le_of_eq e)
  · exact Or.inr e
theorem ltOrGtOfNe (h:a≠b) : a<b∨b<a := by
  obtain e|e|e:=tri a b
  · exact Or.inl e
  · exact False.elim (h e)
  · exact Or.inr e
theorem neIffLtOrGt : a≠b↔a<b∨b<a := ⟨ltOrGtOfNe,fun h=>h.elim ne_of_lt (fun e=>Ne.symm (ne_of_lt e))⟩
theorem ltIffNotGe : a<b↔¬b≤a := ⟨not_le_of_gt,ltOfNotGe⟩
theorem notLtIff : ¬a<b↔b≤a := ⟨leOfNotGt,not_lt_of_ge⟩
theorem notLeIff : ¬a≤b↔b<a := ⟨ltOfNotGe,not_le_of_gt⟩
theorem eqOrGtOfNotLt (h:¬a<b) : a=b∨b<a := by
  obtain e|e|e:=tri a b
  · exact False.elim (h e)
  · exact Or.inl e
  · exact Or.inr e
private theorem mL {x y:A} (h:x≤y) : min x y=x := by rw [l.min_def,if_pos h]
private theorem mR {x y:A} (h:y≤x) : min x y=y := by
  obtain e|e|e:=tri x y
  · exact False.elim (not_le_of_gt e h)
  · cases e;exact mL le_rfl
  · rw [l.min_def,if_neg (not_le_of_gt e)]
private theorem MR {x y:A} (h:x≤y) : max x y=y := by rw [l.max_def,if_pos h]
private theorem ML {x y:A} (h:y≤x) : max x y=x := by
  obtain e|e|e:=tri x y
  · exact False.elim (not_le_of_gt e h)
  · cases e;exact MR le_rfl
  · rw [l.max_def,if_neg (not_le_of_gt e)]
theorem minDef (a b:A) : min a b=if a≤b then a else b := by
  obtain e|e|e:=tri a b
  · rw [mL e.le,if_pos e.le]
  · cases e;rw [mL le_rfl,if_pos le_rfl]
  · rw [mR e.le,if_neg (not_le_of_gt e)]
theorem maxDef (a b:A) : max a b=if a≤b then b else a := by
  obtain e|e|e:=tri a b
  · rw [MR e.le,if_pos e.le]
  · cases e;rw [MR le_rfl,if_pos le_rfl]
  · rw [ML e.le,if_neg (not_le_of_gt e)]
theorem minDefRev (a b:A) : min a b=if b≤a then b else a := by
  obtain e|e|e:=tri a b
  · rw [mL e.le,if_neg (not_le_of_gt e)]
  · cases e;rw [mL le_rfl,if_pos le_rfl]
  · rw [mR e.le,if_pos e.le]
theorem maxDefRev (a b:A) : max a b=if b≤a then a else b := by
  obtain e|e|e:=tri a b
  · rw [MR e.le,if_neg (not_le_of_gt e)]
  · cases e;rw [MR le_rfl,if_pos le_rfl]
  · rw [ML e.le,if_pos e.le]
theorem minInd {p:A→Prop} (ha:a≤b→p a) (hb:b≤a→p b) : p (min a b) := by
  obtain e|e:=totalPA a b
  · rw [mL e];exact ha e
  · rw [mR e];exact hb e
theorem maxInd {p:A→Prop} (ha:b≤a→p a) (hb:a≤b→p b) : p (max a b) := by
  obtain e|e:=totalPA a b
  · rw [MR e];exact hb e
  · rw [ML e];exact ha e
theorem minLeL (a b:A) : min a b≤a := by
  obtain e|e:=totalPA a b
  · rw [mL e]
  · rw [mR e];exact e
theorem minLeR (a b:A) : min a b≤b := by
  obtain e|e:=totalPA a b
  · rw [mL e];exact e
  · rw [mR e]
theorem leMin (h1:c≤a) (h2:c≤b) : c≤min a b := by
  obtain e|e:=totalPA a b
  · rw [mL e];exact h1
  · rw [mR e];exact h2
private theorem leMaxL (a b:A) : a≤max a b := by
  obtain e|e:=totalPA a b
  · rw [MR e];exact e
  · rw [ML e]
private theorem leMaxR (a b:A) : b≤max a b := by
  obtain e|e:=totalPA a b
  · rw [MR e]
  · rw [ML e];exact e
private theorem maxLe (h1:a≤c) (h2:b≤c) : max a b≤c := by
  obtain e|e:=totalPA a b
  · rw [MR e];exact h2
  · rw [ML e];exact h1
theorem eqMin (h1:c≤a) (h2:c≤b) (h3:∀ {d},d≤a→d≤b→d≤c) : c=min a b := le_antisymm (leMin h1 h2) (h3 (minLeL a b) (minLeR a b))
theorem eqMax (h1:a≤c) (h2:b≤c) (h3:∀ {d},a≤d→b≤d→c≤d) : c=max a b := le_antisymm (h3 (leMaxL a b) (leMaxR a b)) (maxLe h1 h2)
theorem minComm (a b:A) : min a b=min b a := eqMin (minLeR a b) (minLeL a b) (fun h1 h2=>leMin h2 h1)
theorem maxComm (a b:A) : max a b=max b a := eqMax (leMaxR a b) (leMaxL a b) (fun h1 h2=>maxLe h2 h1)
theorem minAssoc (a b c:A) : min (min a b) c=min a (min b c) :=
  eqMin (le_trans (minLeL _ _) (minLeL _ _)) (leMin (le_trans (minLeL _ _) (minLeR _ _)) (minLeR _ _)) (fun h1 h2=>leMin (leMin h1 (le_trans h2 (minLeL _ _))) (le_trans h2 (minLeR _ _)))
theorem maxAssoc (a b c:A) : max (max a b) c=max a (max b c) :=
  eqMax (le_trans (leMaxL _ _) (leMaxL _ _)) (maxLe (le_trans (leMaxR _ _) (leMaxL _ _)) (leMaxR _ _)) (fun h1 h2=>maxLe (maxLe h1 (le_trans (leMaxL _ _) h2)) (le_trans (leMaxR _ _) h2))
theorem minLeftComm (a b c:A) : min a (min b c)=min b (min a c) := by rw [←minAssoc,minComm a b,minAssoc]
theorem maxLeftComm (a b c:A) : max a (max b c)=max b (max a c) := by rw [←maxAssoc,maxComm a b,maxAssoc]
theorem minEqL (h:a≤b) : min a b=a := (eqMin le_rfl h (fun e _=>e)).symm
theorem minEqR (h:b≤a) : min a b=b := (eqMin h le_rfl (fun _ e=>e)).symm
theorem maxEqL (h:b≤a) : max a b=a := (eqMax le_rfl h (fun e _=>e)).symm
theorem maxEqR (h:a≤b) : max a b=b := (eqMax h le_rfl (fun _ e=>e)).symm
theorem minSelf (a:A) : min a a=a := minEqL le_rfl
theorem maxSelf (a:A) : max a a=a := maxEqL le_rfl
theorem minEqLLt (h:a<b) : min a b=a := minEqL h.le
theorem minEqRLt (h:b<a) : min a b=b := minEqR h.le
theorem maxEqLLt (h:b<a) : max a b=a := maxEqL h.le
theorem maxEqRLt (h:a<b) : max a b=b := maxEqR h.le
theorem ltMin (h1:a<b) (h2:a<c) : a<min b c := by
  obtain e|e:=totalPA b c
  · rw [mL e];exact h1
  · rw [mR e];exact h2
end Peanlib.CloudLinearDefs
