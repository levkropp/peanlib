
namespace Peanlib.ScopeSumBasicResidual
open Peanlib.SumBasicExact
universe u v w z
theorem inlInjPA (cert:Cert) {α:Type u} {β:Type v} {a b:α} (h:(Sum.inl a:α⊕β)=Sum.inl b) : a=b := by
  obtain ⟨q,e⟩:=leftDecode cert (Sum.inl a:α⊕β) rfl
  exact (Sum.inl.inj e).trans (Sum.inl.inj (h.symm.trans e)).symm
theorem inrInjPA (cert:Cert) {α:Type u} {β:Type v} {a b:β} (h:(Sum.inr a:α⊕β)=Sum.inr b) : a=b := by
  obtain ⟨q,e⟩:=rightDecode cert (Sum.inr a:α⊕β) rfl
  exact (Sum.inr.inj e).trans (Sum.inr.inj (h.symm.trans e)).symm
theorem sumRecCongrPA (cert:Cert) {α:Type u} {β:Type v} (P:α⊕β→Sort w) (f:∀ i,P (.inl i)) (g:∀ i,P (.inr i))
    {x y:α⊕β} (h:x=y) : Sum.rec f g x=cast (congrArg P h.symm) (Sum.rec f g y) := by
  subst y
  rcases caseTag cert x with ⟨a,e⟩|⟨b,e⟩ <;> subst x <;> rfl
theorem sumUpdateLeftPA (cert:Cert) {α:Type u} {β:Type v} {γ:α⊕β→Type w} [DecidableEq α] [DecidableEq (α⊕β)]
    (f:∀ i,γ i) (i j:α) (x:γ (.inl i)) :
    Function.update f (.inl i) x (.inl j)=Function.update (fun j=>f (.inl j)) i x j := by
  by_cases h:j=i
  · subst j
    unfold Function.update
    rw [dif_pos rfl,dif_pos rfl]
  · have hn:(Sum.inl j:α⊕β)≠Sum.inl i:=fun e=>h (inlInjPA cert e)
    unfold Function.update
    rw [dif_neg hn,dif_neg h]
theorem sumUpdateRightPA (cert:Cert) {α:Type u} {β:Type v} {γ:α⊕β→Type w} [DecidableEq β] [DecidableEq (α⊕β)]
    (f:∀ i,γ i) (i j:β) (x:γ (.inr i)) :
    Function.update f (.inr i) x (.inr j)=Function.update (fun j=>f (.inr j)) i x j := by
  by_cases h:j=i
  · subst j
    unfold Function.update
    rw [dif_pos rfl,dif_pos rfl]
  · have hn:(Sum.inr j:α⊕β)≠Sum.inr i:=fun e=>h (inrInjPA cert e)
    unfold Function.update
    rw [dif_neg hn,dif_neg h]
theorem sumElimInjPA (cert:Cert) {α:Type u} {β:Type v} {γ:Sort w} (f:α→γ) (g:β→γ) (hf:Function.Injective f) (hg:Function.Injective g)
    (cross:∀ a b,f a≠g b) : Function.Injective (Sum.elim f g) := by
  intro x y h
  rcases caseTag cert x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag cert y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact congrArg Sum.inl (hf h)
  · exact False.elim (cross a b h)
  · exact False.elim (cross b a h.symm)
  · exact congrArg Sum.inr (hg h)
theorem sumMapInjPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) (hf:Function.Injective f) (hg:Function.Injective g) :
    Function.Injective (Sum.map f g) := by
  intro x y h
  rcases caseTag cert x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag cert y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact congrArg Sum.inl (hf (inlInjPA cert h))
  · exact False.elim (neqLR cert (f a) (g b) h)
  · exact False.elim (neqRL cert (f b) (g a) h)
  · exact congrArg Sum.inr (hg (inrInjPA cert h))
theorem sumMapSurjPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) (hf:Function.Surjective f) (hg:Function.Surjective g) :
    Function.Surjective (Sum.map f g) := by
  intro y
  rcases caseTag cert y with ⟨a,e⟩|⟨b,e⟩ <;> subst y
  · obtain ⟨q,hq⟩:=hf a;exact ⟨Sum.inl q,congrArg Sum.inl hq⟩
  · obtain ⟨q,hq⟩:=hg b;exact ⟨Sum.inr q,congrArg Sum.inr hq⟩
theorem sumMapBijPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) (hf:Function.Bijective f) (hg:Function.Bijective g) :
    Function.Bijective (Sum.map f g) := ⟨sumMapInjPA cert f g hf.1 hg.1,sumMapSurjPA cert f g hf.2 hg.2⟩
theorem sumElimIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Sort w} (f:α→γ) (g:β→γ) :
    Function.Injective (Sum.elim f g)↔Function.Injective f∧Function.Injective g∧∀ a b,f a≠g b := by
  constructor
  · intro h
    exact ⟨fun a b e=>inlInjPA cert (h (show Sum.elim f g (.inl a)=Sum.elim f g (.inl b) from e)),
      fun a b e=>inrInjPA cert (h (show Sum.elim f g (.inr a)=Sum.elim f g (.inr b) from e)),
      fun a b e=>neqLR cert a b (h (show Sum.elim f g (.inl a)=Sum.elim f g (.inr b) from e))⟩
  · rintro ⟨hf,hg,hcross⟩
    exact sumElimInjPA cert f g hf hg hcross
theorem sumMapInjIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) :
    Function.Injective (Sum.map f g)↔Function.Injective f∧Function.Injective g := by
  constructor
  · intro h
    exact ⟨fun a b e=>inlInjPA cert (h (show Sum.map f g (.inl a)=Sum.map f g (.inl b) from congrArg Sum.inl e)),
      fun a b e=>inrInjPA cert (h (show Sum.map f g (.inr a)=Sum.map f g (.inr b) from congrArg Sum.inr e))⟩
  · rintro ⟨hf,hg⟩;exact sumMapInjPA cert f g hf hg
theorem sumMapSurjIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) :
    Function.Surjective (Sum.map f g)↔Function.Surjective f∧Function.Surjective g := by
  constructor
  · intro h
    constructor
    · intro a
      obtain ⟨x,e⟩:=h (Sum.inl a)
      rcases caseTag cert x with ⟨q,ex⟩|⟨q,ex⟩ <;> subst x
      · exact ⟨q,inlInjPA cert e⟩
      · exact False.elim (neqRL cert a (g q) e)
    · intro b
      obtain ⟨x,e⟩:=h (Sum.inr b)
      rcases caseTag cert x with ⟨q,ex⟩|⟨q,ex⟩ <;> subst x
      · exact False.elim (neqLR cert (f q) b e)
      · exact ⟨q,inrInjPA cert e⟩
  · rintro ⟨hf,hg⟩;exact sumMapSurjPA cert f g hf hg
theorem sumMapBijIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) :
    Function.Bijective (Sum.map f g)↔Function.Bijective f∧Function.Bijective g := by
  constructor
  · intro h
    have hi:=(sumMapInjIffPA cert f g).mp h.1
    have hs:=(sumMapSurjIffPA cert f g).mp h.2
    exact ⟨⟨hi.1,hs.1⟩,⟨hi.2,hs.2⟩⟩
  · rintro ⟨hf,hg⟩;exact sumMapBijPA cert f g hf hg
def psumTag {α:Sort u} {β:Sort v} : PSum α β→Nat | .inl _=>0 | .inr _=>1
theorem psumLeftDecode (cert:Cert) {α:Sort u} {β:Sort v} (x:PSum α β) (h:psumTag x=0) : ∃ a,x=.inl a := by
  cases x with
  | inl a=>exact ⟨a,rfl⟩
  | inr b=>exact False.elim (distinct cert h.symm)
theorem psumRightDecode (cert:Cert) {α:Sort u} {β:Sort v} (x:PSum α β) (h:psumTag x=1) : ∃ b,x=.inr b := by
  cases x with
  | inl a=>exact False.elim (distinct cert h)
  | inr b=>exact ⟨b,rfl⟩
theorem psumInlPA (cert:Cert) {α:Sort u} {β:Sort v} {a b:α} (h:(PSum.inl a:PSum α β)=PSum.inl b) : a=b := by
  obtain ⟨q,e⟩:=psumLeftDecode cert (PSum.inl a:PSum α β) rfl
  exact (PSum.inl.inj e).trans (PSum.inl.inj (h.symm.trans e)).symm
theorem psumInrPA (cert:Cert) {α:Sort u} {β:Sort v} {a b:β} (h:(PSum.inr a:PSum α β)=PSum.inr b) : a=b := by
  obtain ⟨q,e⟩:=psumRightDecode cert (PSum.inr a:PSum α β) rfl
  exact (PSum.inr.inj e).trans (PSum.inr.inj (h.symm.trans e)).symm
end Peanlib.ScopeSumBasicResidual
