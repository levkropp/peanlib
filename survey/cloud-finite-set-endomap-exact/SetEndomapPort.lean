import FiniteEndomapPort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Preorder.Finite
namespace Peanlib.CloudFiniteSetEndomap
open Peanlib.CloudFiniteEndomap
universe u
variable {A : Type u} {s : Set A} {f : A → A}
private def restrictMap (hm : Set.MapsTo f s s) : s → s := fun a => ⟨f a.val, hm a.property⟩
private theorem restrictInj (hm : Set.MapsTo f s s) (hi : Set.InjOn f s) : Function.Injective (restrictMap hm) :=
  fun a b e => Subtype.ext (hi a.property b.property (congrArg Subtype.val e))
private theorem unrestrictInj (hm : Set.MapsTo f s s) (hi : Function.Injective (restrictMap hm)) : Set.InjOn f s :=
  fun _ ha _ hb q => congrArg Subtype.val (hi (Subtype.ext q : restrictMap hm ⟨_,ha⟩ = restrictMap hm ⟨_,hb⟩))
private theorem restrictSurj (hm : Set.MapsTo f s s) (hs : Set.SurjOn f s s) : Function.Surjective (restrictMap hm) := by
  intro ⟨y,hy⟩
  obtain ⟨x,hx,hxy⟩ := hs hy
  exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
private theorem unrestrictSurj (hm : Set.MapsTo f s s) (hs : Function.Surjective (restrictMap hm)) : Set.SurjOn f s s := by
  intro y hy
  obtain ⟨x,hxy⟩ := hs ⟨y,hy⟩
  exact ⟨x.val,x.property,congrArg Subtype.val hxy⟩
theorem surjOnIffBij (hs : s.Finite) (hm : Set.MapsTo f s s) :
    Set.SurjOn f s s ↔ Set.BijOn f s s := by
  letI : Finite s := hs
  exact ⟨fun h => ⟨hm,unrestrictInj hm (finiteInjIffSurj.mpr (restrictSurj hm h)),h⟩, fun h => h.2.2⟩
theorem injOnIffBij (hs : s.Finite) (hm : Set.MapsTo f s s) :
    Set.InjOn f s ↔ Set.BijOn f s s := by
  letI : Finite s := hs
  exact ⟨fun h => ⟨hm,h,unrestrictSurj hm (finiteInjIffSurj.mp (restrictInj hm h))⟩, fun h => h.2.1⟩
#print axioms surjOnIffBij
#print axioms injOnIffBij
end Peanlib.CloudFiniteSetEndomap
namespace Peanlib.CloudFiniteSetEndomap
open Peanlib.CloudFiniteEndomap
universe u
private theorem stepUp {A:Type u} [Preorder A] {f:A→A} (hm:StrictMono f) (x:A)
    (hx:x<f x) (k:Nat) : f^[k] x < f^[k+1] x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k hk => exact hk (f x) (hm hx)
private theorem stepDown {A:Type u} [Preorder A] {f:A→A} (hm:StrictMono f) (x:A)
    (hx:f x<x) (k:Nat) : f^[k+1] x < f^[k] x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k hk => exact hk (f x) (hm hx)
private theorem iterateUp {A:Type u} [Preorder A] {f:A→A} (hm:StrictMono f) (x:A)
    (hx:x<f x) (n:Nat) : x < f^[n+1] x := by
  induction n with
  | zero => exact hx
  | succ n ih => exact lt_trans ih (stepUp hm x hx (n+1))
private theorem iterateDown {A:Type u} [Preorder A] {f:A→A} (hm:StrictMono f) (x:A)
    (hx:f x<x) (n:Nat) : f^[n+1] x < x := by
  induction n with
  | zero => exact hx
  | succ n ih => exact lt_trans (stepDown hm x hx (n+1)) ih
theorem strictMonoPt {A:Type u} [ord:LinearOrder A] [Finite A] {f:A→A} {x:A}
    (hf:@StrictMono A A (@PartialOrder.toPreorder A (@LinearOrder.toPartialOrder A ord)) (@PartialOrder.toPreorder A (@LinearOrder.toPartialOrder A ord)) f) : f x=x := by
  letI : PartialOrder A := ord.toPartialOrder
  letI : Preorder A := ord.toPartialOrder.toPreorder
  have hi:Function.Injective f := by
    intro a b h
    cases lt_trichotomy a b with
    | inl hab => exact False.elim ((lt_irrefl _) (h ▸ hf hab))
    | inr hab =>
      cases hab with
      | inl he => exact he
      | inr hl => exact False.elim ((lt_irrefl _) (h ▸ hf hl))
  have per : ∃ n : Nat, 0 < n ∧ f^[n] x = x := finitePeriodic hi x
  cases per with
  | intro n h =>
    cases h with
    | intro hn he =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero 0 hn)
      | succ n =>
        cases lt_trichotomy (f x) x with
        | inl hx => exact False.elim ((lt_irrefl _) (he ▸ iterateDown hf x hx n))
        | inr hx =>
          cases hx with
          | inl eq => exact eq
          | inr hl => exact False.elim ((lt_irrefl _) (he ▸ iterateUp hf x hl n))
#print axioms strictMonoPt
end Peanlib.CloudFiniteSetEndomap
