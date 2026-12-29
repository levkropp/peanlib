import CompareTagExact
import Mathlib.Data.List.Shortlex
namespace Peanlib.ShortlexPorts
open Peanlib.CompareTagExact
universe u
set_option maxHeartbeats 16000000

theorem prodLex {α:Type u} {β:Type v} (R:α→α→Prop) (S:β→β→Prop) (p q:α×β) : Prod.Lex R S p q ↔ R p.1 q.1∨p.1=q.1∧S p.2 q.2 := by
  cases p with
  | mk a b =>
    cases q with
    | mk c d =>
      constructor
      · intro h; cases h with | left _ _ h => exact Or.inl h | right _ h => exact Or.inr ⟨rfl,h⟩
      · intro h; cases h with | inl h=>exact .left _ _ h | inr h=>obtain ⟨h,s⟩:=h; change a=c at h; subst c; exact .right _ s
theorem split {α:Type u} (R:α→α→Prop) (l r:List α) :
    List.Shortlex R l r ↔ l.length<r.length ∨ l.length=r.length ∧ List.Lex R l r :=
  prodLex (·<·) (List.Lex R) (l.length,l) (r.length,r)

theorem lexEqual {α:Type u} (R:α→α→Prop) [Std.Trichotomous R]
    (l r:List α) (h:¬List.Lex R l r) (k:¬List.Lex R r l) : l=r := by
  induction l generalizing r with
  | nil => cases r with | nil=>rfl | cons b r=>exact False.elim (h .nil)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim (k .nil)
    | cons b r =>
      have e : a=b := Std.Trichotomous.trichotomous a b (fun z=>h (.rel z)) (fun z=>k (.rel z))
      subst b
      exact congrArg (List.cons a) (ih r (fun z=>h (.cons z)) (fun z=>k (.cons z)))

theorem trich : ∀ {α:Type u} {R:α→α→Prop} [Std.Trichotomous R], Std.Trichotomous (List.Shortlex R) := by
  intro α R inst
  refine ⟨fun l r h k=>?_⟩
  have q := cmpComparesCF l.length r.length
  cases e:cmp l.length r.length with
  | lt => exact False.elim (h ((split R l r).mpr (.inl (by rw [e] at q;exact q))))
  | gt => exact False.elim (k ((split R r l).mpr (.inl (by rw [e] at q;exact q))))
  | eq =>
    rw [e] at q
    have e' : l.length=r.length := q
    exact lexEqual R l r
      (fun z=>h ((split R l r).mpr (.inr ⟨e',z⟩)))
      (fun z=>k ((split R r l).mpr (.inr ⟨e'.symm,z⟩)))

theorem lexAsymm {α:Type u} (R:α→α→Prop) [Std.Asymm R] {l r:List α} (h:List.Lex R l r) :
    ¬List.Lex R r l := by
  induction h with
  | nil => intro z; cases z
  | rel h =>
    intro z
    cases z with
    | rel z => exact Std.Asymm.asymm _ _ h z
    | cons z => exact Std.Asymm.asymm _ _ h h
  | cons h ih =>
    intro z
    cases z with
    | rel z => exact Std.Asymm.asymm _ _ z z
    | cons z => exact ih z

theorem asymm : ∀ {α:Type u} {R:α→α→Prop} [Std.Asymm R], Std.Asymm (List.Shortlex R) := by
  intro α R inst
  refine ⟨fun l r h k=>?_⟩
  rcases (split R l r).mp h with h | ⟨he,hl⟩
  · have a := (cmpLtIffCF l.length r.length).mpr h
    rcases (split R r l).mp k with k | ⟨e,_⟩
    · have b := (cmpGtIffCF l.length r.length).mpr k
      exact Ordering.noConfusion (a.symm.trans b)
    · have b := (cmpEqIffCF l.length r.length).mpr e.symm
      exact Ordering.noConfusion (a.symm.trans b)
  · rcases (split R r l).mp k with k | ⟨_,kl⟩
    · have a := (cmpEqIffCF l.length r.length).mpr he
      have b := (cmpGtIffCF l.length r.length).mpr k
      exact Ordering.noConfusion (a.symm.trans b)
    · exact lexAsymm R hl kl
end Peanlib.ShortlexPorts
#print axioms Peanlib.ShortlexPorts.trich
#print axioms Peanlib.ShortlexPorts.asymm
