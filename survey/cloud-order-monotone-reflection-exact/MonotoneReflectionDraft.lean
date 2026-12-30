-- Source-only draft: exact pointwise ordered interval partition witnesses.
import CompareTagExact
import Mathlib.Order.Monotone.Basic
namespace Peanlib.CloudMonotoneReflection
open Peanlib.CompareTagExact
universe u v
variable {α:Type u} {β:Type v} [LinearOrder α]
local instance (priority := 3000) suppliedPartial : PartialOrder α := @LinearOrder.toPartialOrder α ‹LinearOrder α›
local instance (priority := 3000) suppliedPreorder : Preorder α := @PartialOrder.toPreorder α suppliedPartial
local instance (priority := 3000) suppliedLE : LE α := @Preorder.toLE α suppliedPreorder
local instance (priority := 3000) suppliedLT : LT α := @Preorder.toLT α suppliedPreorder
local instance (priority := 3000) suppliedMin : Min α := @LinearOrder.toMin α ‹LinearOrder α›
local instance (priority := 3000) suppliedMax : Max α := @LinearOrder.toMax α ‹LinearOrder α›
local instance (priority := 3000) suppliedOrd : Ord α := @LinearOrder.toOrd α ‹LinearOrder α›
local instance (priority := 3000) suppliedDecLE : DecidableLE α := @LinearOrder.toDecidableLE α ‹LinearOrder α›
local instance (priority := 3000) suppliedDecLT : DecidableLT α := @LinearOrder.toDecidableLT α ‹LinearOrder α›
set_option maxHeartbeats 0
private theorem triPA (x y:α) : x<y ∨ x=y ∨ y<x := by
  cases h:cmp x y with
  | lt=>exact Or.inl ((cmpLtIffCF x y).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF x y).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF x y).mp h))
private theorem leOrGt (a b:α) : a≤b ∨ b<a := by
  obtain h|h|h:=triPA a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h
section PreorderTarget
variable [Preorder β]
local instance (priority := 3000) suppliedLEB : LE β := @Preorder.toLE β ‹Preorder β›
local instance (priority := 3000) suppliedLTB : LT β := @Preorder.toLT β ‹Preorder β›
def monoCF (f:α→β) : Prop := ∀ {x y:α}, x≤y→f x≤f y
def antiCF (f:α→β) : Prop := ∀ {x y:α}, x≤y→f y≤f x
def strictMonoCF (f:α→β) : Prop := ∀ {x y:α}, x<y→f x<f y
def strictAntiCF (f:α→β) : Prop := ∀ {x y:α}, x<y→f y<f x
def monoOnCF (f:α→β) (s:α→Prop) : Prop := ∀ {x:α}, s x→∀ {y:α}, s y→x≤y→f x≤f y
def antiOnCF (f:α→β) (s:α→Prop) : Prop := ∀ {x:α}, s x→∀ {y:α}, s y→x≤y→f y≤f x
def strictMonoOnCF (f:α→β) (s:α→Prop) : Prop := ∀ {x:α}, s x→∀ {y:α}, s y→x<y→f x<f y
def strictAntiOnCF (f:α→β) (s:α→Prop) : Prop := ∀ {x:α}, s x→∀ {y:α}, s y→x<y→f y<f x

theorem monoOnLe {f:α→β} {s:α→Prop} (hf:strictMonoOnCF f s) {a b:α} (ha:s a) (hb:s b) : f a≤f b↔a≤b := by
  constructor
  · intro h
    obtain q|q:=leOrGt a b
    · exact q
    · exact False.elim (not_le_of_gt (hf hb ha q) h)
  · intro h
    obtain q|q|q:=triPA a b
    · exact (hf ha hb q).le
    · exact le_of_eq (congrArg f q)
    · exact False.elim (not_le_of_gt q h)
theorem antiOnLe {f:α→β} {s:α→Prop} (hf:strictAntiOnCF f s) {a b:α} (ha:s a) (hb:s b) : f a≤f b↔b≤a := by
  constructor
  · intro h
    obtain q|q:=leOrGt b a
    · exact q
    · exact False.elim (not_le_of_gt (hf ha hb q) h)
  · intro h
    obtain q|q|q:=triPA b a
    · exact (hf hb ha q).le
    · exact le_of_eq (congrArg f q.symm)
    · exact False.elim (not_le_of_gt q h)
theorem monoOnEq {f:α→β} {s:α→Prop} (hf:strictMonoOnCF f s) {a b:α} (ha:s a) (hb:s b) : f a=f b↔a=b :=
  ⟨fun h=>le_antisymm ((monoOnLe hf ha hb).mp (le_of_eq h)) ((monoOnLe hf hb ha).mp (le_of_eq h.symm)),congrArg f⟩
theorem antiOnEq {f:α→β} {s:α→Prop} (hf:strictAntiOnCF f s) {a b:α} (ha:s a) (hb:s b) : f a=f b↔b=a :=
  ⟨fun h=>le_antisymm ((antiOnLe hf ha hb).mp (le_of_eq h)) ((antiOnLe hf hb ha).mp (le_of_eq h.symm)),fun h=>congrArg f h.symm⟩
theorem monoOnLt {f:α→β} {s:α→Prop} (hf:strictMonoOnCF f s) {a b:α} (ha:s a) (hb:s b) : f a<f b↔a<b := by
  constructor
  · intro h
    obtain q|q|q:=triPA a b
    · exact q
    · exact False.elim (not_le_of_gt h (le_of_eq (congrArg f q.symm)))
    · exact False.elim (not_le_of_gt h (hf hb ha q).le)
  · exact hf ha hb
theorem antiOnLt {f:α→β} {s:α→Prop} (hf:strictAntiOnCF f s) {a b:α} (ha:s a) (hb:s b) : f a<f b↔b<a := by
  constructor
  · intro h
    obtain q|q|q:=triPA b a
    · exact q
    · exact False.elim (not_le_of_gt h (le_of_eq (congrArg f q)))
    · exact False.elim (not_le_of_gt h (hf ha hb q).le)
  · exact hf hb ha
private theorem monoUniv {f:α→β} (hf:strictMonoCF f) : strictMonoOnCF f (fun _=>True) := fun {_} _ {_} _ h=>hf h
private theorem antiUniv {f:α→β} (hf:strictAntiCF f) : strictAntiOnCF f (fun _=>True) := fun {_} _ {_} _ h=>hf h
theorem monoLe {f:α→β} (hf:strictMonoCF f) {a b:α} : f a≤f b↔a≤b := monoOnLe (monoUniv hf) trivial trivial
theorem antiLe {f:α→β} (hf:strictAntiCF f) {a b:α} : f a≤f b↔b≤a := antiOnLe (antiUniv hf) trivial trivial
theorem monoLt {f:α→β} (hf:strictMonoCF f) {a b:α} : f a<f b↔a<b := monoOnLt (monoUniv hf) trivial trivial
theorem antiLt {f:α→β} (hf:strictAntiCF f) {a b:α} : f a<f b↔b<a := antiOnLt (antiUniv hf) trivial trivial

theorem monoOnCompares {f:α→β} {s:α→Prop} (hf:strictMonoOnCF f s) {a b:α} (ha:s a) (hb:s b) : ∀ {o:Ordering}, o.Compares (f a) (f b)↔o.Compares a b := by
  intro o;cases o
  · exact monoOnLt hf ha hb
  · exact monoOnEq hf ha hb
  · exact monoOnLt hf hb ha
theorem antiOnCompares {f:α→β} {s:α→Prop} (hf:strictAntiOnCF f s) {a b:α} (ha:s a) (hb:s b) {o:Ordering} : o.Compares (f a) (f b)↔o.Compares b a := by
  cases o
  · exact antiOnLt hf ha hb
  · exact antiOnEq hf ha hb
  · exact antiOnLt hf hb ha
theorem monoCompares {f:α→β} (hf:strictMonoCF f) {a b:α} {o:Ordering} : o.Compares (f a) (f b)↔o.Compares a b := monoOnCompares (monoUniv hf) trivial trivial
theorem antiCompares {f:α→β} (hf:strictAntiCF f) {a b:α} {o:Ordering} : o.Compares (f a) (f b)↔o.Compares b a := antiOnCompares (antiUniv hf) trivial trivial

theorem monoInjective {f:α→β} (hf:strictMonoCF f) : ∀ {x y:α}, f x=f y→x=y := fun {_ _} h=>(monoOnEq (monoUniv hf) trivial trivial).mp h
theorem antiInjective {f:α→β} (hf:strictAntiCF f) : ∀ {x y:α}, f x=f y→x=y := fun {_ _} h=>((antiOnEq (antiUniv hf) trivial trivial).mp h).symm
theorem monoInjOn {f:α→β} {s:α→Prop} (hf:strictMonoOnCF f s) : ∀ {x:α}, s x→∀ {y:α}, s y→f x=f y→x=y := fun {_} hx {_} hy h=>(monoOnEq hf hx hy).mp h
theorem antiInjOn {f:α→β} {s:α→Prop} (hf:strictAntiOnCF f s) : ∀ {x:α}, s x→∀ {y:α}, s y→f x=f y→x=y := fun {_} hx {_} hy h=>((antiOnEq hf hx hy).mp h).symm

theorem monoMaxImage {f:α→β} (hf:strictMonoCF f) {a:α} (hmax:∀ p, p≤f a) (x:α) : x≤a := (monoLe hf).mp (hmax (f x))
theorem monoMinImage {f:α→β} (hf:strictMonoCF f) {a:α} (hmin:∀ p, f a≤p) (x:α) : a≤x := (monoLe hf).mp (hmin (f x))
theorem antiMinImage {f:α→β} (hf:strictAntiCF f) {a:α} (hmax:∀ p, p≤f a) (x:α) : a≤x := (antiLe hf).mp (hmax (f x))
theorem antiMaxImage {f:α→β} (hf:strictAntiCF f) {a:α} (hmin:∀ p, f a≤p) (x:α) : x≤a := (antiLe hf).mp (hmin (f x))

theorem monoReflectLt {f:α→β} (hf:monoCF f) {a b:α} (h:f a<f b) : a<b := by
  obtain q|q|q:=triPA a b
  · exact q
  · exact False.elim (not_le_of_gt h (hf (le_of_eq q.symm)))
  · exact False.elim (not_le_of_gt h (hf q.le))
theorem antiReflectLt {f:α→β} (hf:antiCF f) {a b:α} (h:f a<f b) : b<a := by
  obtain q|q|q:=triPA b a
  · exact q
  · exact False.elim (not_le_of_gt h (hf (le_of_eq q.symm)))
  · exact False.elim (not_le_of_gt h (hf q.le))
theorem monoOnReflectLt {f:α→β} {s:α→Prop} (hf:monoOnCF f s) {a b:α} (ha:s a) (hb:s b) (h:f a<f b) : a<b := by
  obtain q|q|q:=triPA a b
  · exact q
  · exact False.elim (not_le_of_gt h (hf hb ha (le_of_eq q.symm)))
  · exact False.elim (not_le_of_gt h (hf hb ha q.le))
theorem antiOnReflectLt {f:α→β} {s:α→Prop} (hf:antiOnCF f s) {a b:α} (ha:s a) (hb:s b) (h:f a<f b) : b<a := by
  obtain q|q|q:=triPA b a
  · exact q
  · exact False.elim (not_le_of_gt h (hf ha hb (le_of_eq q.symm)))
  · exact False.elim (not_le_of_gt h (hf ha hb q.le))
end PreorderTarget

section PartialOrderTarget
variable [PartialOrder β]
local instance (priority := 3000) suppliedPreorderB : Preorder β := @PartialOrder.toPreorder β ‹PartialOrder β›
local instance (priority := 3000) suppliedLEP : LE β := @Preorder.toLE β suppliedPreorderB
local instance (priority := 3000) suppliedLTP : LT β := @Preorder.toLT β suppliedPreorderB

theorem monoStrictIff {f:α→β} (hf:monoCF f) : strictMonoCF f↔(∀ {x y:α}, f x=f y→x=y) := by
  constructor
  · exact monoInjective
  · intro hi a b h
    apply lt_of_le_of_ne (hf h.le)
    intro eq
    exact lt_irrefl _ (hi eq ▸ h)
theorem antiStrictIff {f:α→β} (hf:antiCF f) : strictAntiCF f↔(∀ {x y:α}, f x=f y→x=y) := by
  constructor
  · exact antiInjective
  · intro hi a b h
    apply lt_of_le_of_ne (hf h.le)
    intro eq
    exact lt_irrefl _ (hi eq.symm ▸ h)
theorem monoOnStrictIff {f:α→β} {s:α→Prop} (hf:monoOnCF f s) : strictMonoOnCF f s↔(∀ {x:α}, s x→∀ {y:α}, s y→f x=f y→x=y) := by
  constructor
  · exact monoInjOn
  · intro hi a ha b hb h
    apply lt_of_le_of_ne (hf ha hb h.le)
    intro eq
    exact lt_irrefl _ (hi ha hb eq ▸ h)
theorem antiOnStrictIff {f:α→β} {s:α→Prop} (hf:antiOnCF f s) : strictAntiOnCF f s↔(∀ {x:α}, s x→∀ {y:α}, s y→f x=f y→x=y) := by
  constructor
  · exact antiInjOn
  · intro hi a ha b hb h
    apply lt_of_le_of_ne (hf ha hb h.le)
    intro eq
    exact lt_irrefl _ (hi ha hb eq.symm ▸ h)
end PartialOrderTarget

section LinearOrderTarget
variable [LinearOrder β]
local instance (priority := 3000) suppliedPartialB : PartialOrder β := @LinearOrder.toPartialOrder β ‹LinearOrder β›
local instance (priority := 3000) suppliedPreorderBL : Preorder β := @PartialOrder.toPreorder β suppliedPartialB
local instance (priority := 3000) suppliedLEBL : LE β := @Preorder.toLE β suppliedPreorderBL
local instance (priority := 3000) suppliedLTBL : LT β := @Preorder.toLT β suppliedPreorderBL
local instance (priority := 3000) suppliedOrdB : Ord β := @LinearOrder.toOrd β ‹LinearOrder β›

theorem monoOnCmp {f:α→β} {s:α→Prop} {x y:α} (hf:strictMonoOnCF f s) (hx:s x) (hy:s y) : cmp (f x) (f y)=cmp x y := by
  cases h:cmp x y
  · exact (cmpLtIffCF (f x) (f y)).mpr (hf hx hy ((cmpLtIffCF x y).mp h))
  · exact (cmpEqIffCF (f x) (f y)).mpr (congrArg f ((cmpEqIffCF x y).mp h))
  · exact (cmpGtIffCF (f x) (f y)).mpr (hf hy hx ((cmpGtIffCF x y).mp h))
theorem antiOnCmp {f:α→β} {s:α→Prop} {x y:α} (hf:strictAntiOnCF f s) (hx:s x) (hy:s y) : cmp (f x) (f y)=cmp y x := by
  cases h:cmp y x
  · exact (cmpLtIffCF (f x) (f y)).mpr (hf hy hx ((cmpLtIffCF y x).mp h))
  · exact (cmpEqIffCF (f x) (f y)).mpr (congrArg f ((cmpEqIffCF y x).mp h).symm)
  · exact (cmpGtIffCF (f x) (f y)).mpr (hf hx hy ((cmpGtIffCF y x).mp h))
theorem monoCmp {f:α→β} (hf:strictMonoCF f) (x y:α) : cmp (f x) (f y)=cmp x y := monoOnCmp (monoUniv hf) trivial trivial
theorem antiCmp {f:α→β} (hf:strictAntiCF f) (x y:α) : cmp (f x) (f y)=cmp y x := antiOnCmp (antiUniv hf) trivial trivial
end LinearOrderTarget

theorem injectiveOfLtNe {f:α→β} (h:∀ x y, x<y→f x≠f y) : ∀ {x y:α}, f x=f y→x=y := by
  intro x y he
  obtain q|q|q:=triPA x y
  · exact False.elim (h x y q he)
  · exact q
  · exact False.elim (h y x q he.symm)
end Peanlib.CloudMonotoneReflection
