import FinitePreimagePort
import Mathlib.Data.Set.Finite.Basic
namespace Peanlib.CloudInfiniteImageFiniteChoice
open Peanlib.CloudFinitePreimage Peanlib.CloudFiniteSum
universe u v
variable {A:Type u} {B:Type v}
abbrev ImagePred (s:A→Prop) (f:A→B) := {b:B // ∃ a:A,s a ∧ f a=b}
abbrev RestrInj (s:A→Prop) (f:A→B) :=
  ∀ ⦃a:A⦄,s a→∀ ⦃b:A⦄,s b→f a=f b→a=b
theorem ofFiniteImage {s:A→Prop} {f:A→B} (h:Finite (ImagePred s f)) (hi:RestrInj s f) :
    Finite {a:A // s a} := @finiteImage A B s f hi h
theorem infiniteImage {s:A→Prop} {f:A→B} (hi:RestrInj s f) (hs:¬Finite {a:A // s a}) :
    ¬Finite (ImagePred s f) :=
  fun h=>hs (ofFiniteImage h hi)
theorem infiniteRange [h:Infinite A] {f:A→B} (hi:Function.Injective f) :
    ¬Finite {x:B // ∃ a:A,f a=x} :=
  fun hf=>h.not_finite (@finiteRange B A f hi hf)
theorem notInjOn {f:A→B} {s:A→Prop} (hs:¬Finite {a:A // s a}) (hf:Finite (ImagePred s f)) :
    ¬RestrInj s f := fun hi=>hs (ofFiniteImage hf hi)
-- Finite logical decidability only under double negation. It can be used
-- in a contradiction without demanding a global decision procedure.
private theorem notNotDec (n:Nat) : ∀ P:Fin n→Prop, ¬¬ Nonempty (∀ i,Decidable (P i)) := by
  induction n with
  | zero =>
    intro P h
    exact h ⟨fun i=>False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | succ n ih =>
    intro P deny
    have head : ¬¬ (P (fzero n) ∨ ¬P (fzero n)) := fun k=>k (Or.inr (fun hp=>k (Or.inl hp)))
    apply head
    intro h
    apply ih (fun i=>P i.succ)
    intro ⟨tail⟩
    apply deny
    cases h with
    | inl hp => exact ⟨finCasesCF (motive:=fun i=>Decidable (P i)) (.isTrue hp) tail⟩
    | inr hp => exact ⟨finCasesCF (motive:=fun i=>Decidable (P i)) (.isFalse hp) tail⟩
theorem notInjective {X:Sort u} {Y:Sort v} [hx:Infinite X] [hy:Finite Y] (f:X→Y) :
    ¬Function.Injective f := by
  intro hf
  cases hy with
  | @intro n e =>
    let j:X→Fin n:=fun x=>e.toFun (f x)
    have hj:Function.Injective j := fun {_ _} h=>hf ((e.left_inv _).symm.trans ((congrArg e.invFun h).trans (e.left_inv _)))
    apply notNotDec n (fun i=>∃ x:X,j x=i)
    intro ⟨dec⟩
    let finiteR := finiteSlice n (fun i=>∃ x:X,j x=i) dec
    exact hx.not_finite (@finiteRange (Fin n) X j hj finiteR)
theorem mapsToInfinite {s:A→Prop} {t:B→Prop} {f:A→B} (hi:RestrInj s f)
    (hm:∀ ⦃a:A⦄, s a→t (f a)) (hs:¬Finite {a:A//s a}) :
    ¬Finite {b:B//t b} := by
  intro ht
  let F:{a:A//s a}→{b:B//t b}:=fun a=>⟨f a.val,hm a.property⟩
  exact @notInjective _ _ ⟨hs⟩ ht F (fun {a b} e=>Subtype.ext (hi a.property b.property (congrArg Subtype.val e)))
theorem infiniteMono {s t:A→Prop} (h:∀ ⦃a:A⦄,s a→t a) (hs:¬Finite {a:A//s a}) :
    ¬Finite {a:A//t a} :=
  mapsToInfinite (f:=fun a:A=>a) (fun {a} _ {b} _ e=>e) h hs
theorem infiniteOfInjectiveMem [hx:Infinite A] {s:B→Prop} {f:A→B} (hi:Function.Injective f)
    (hf:∀ x:A,s (f x)) : ¬Finite {b:B//s b} := by
  intro h
  let F:A→{b:B//s b}:=fun a=>⟨f a,hf a⟩
  exact @notInjective _ _ hx h F (fun {_ _} e=>hi (congrArg Subtype.val e))
abbrev Image2Pred {C:Type w} (f:A→B→C) (s:A→Prop) (t:B→Prop) (c:C) :=
  ∃ a:A,s a ∧ ∃ b:B,t b ∧ f a b=c
theorem image2Left {C:Type w} {f:A→B→C} {s:A→Prop} {t:B→Prop} {b:B}
    (hs:¬Finite {a:A//s a}) (hb:t b) (hi:RestrInj s (fun a=>f a b)) :
    ¬Finite {c:C//Image2Pred f s t c} :=
  mapsToInfinite hi (fun {a} ha=>⟨a,ha,b,hb,rfl⟩) hs
theorem image2Right {C:Type w} {f:A→B→C} {s:A→Prop} {t:B→Prop} {a:A}
    (ht:¬Finite {b:B//t b}) (ha:s a) (hi:RestrInj t (f a)) :
    ¬Finite {c:C//Image2Pred f s t c} :=
  mapsToInfinite hi (fun {b} hb=>⟨a,ha,b,hb,rfl⟩) ht
#print axioms ofFiniteImage
#print axioms infiniteImage
#print axioms infiniteRange
#print axioms notInjOn
#print axioms notInjective
#print axioms mapsToInfinite
#print axioms infiniteMono
#print axioms infiniteOfInjectiveMem
#print axioms image2Left
#print axioms image2Right
end Peanlib.CloudInfiniteImageFiniteChoice
