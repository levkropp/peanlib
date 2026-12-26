
namespace Peanlib.ScopeProdPair
open Peanlib.SumBasicExact
universe u v w z
def pairCell {α:Type u} {β:Type v} (p:α×β) (i:Nat) : α⊕β :=
  if i=0 then .inl p.1 else .inr p.2
theorem pairCellEqPA (cert:Cert) {α:Type u} {β:Type v} (p q:α×β) (h1:p.1=q.1) (h2:p.2=q.2)
    (i:Nat) (hi:i<2) : pairCell p i=pairCell q i := by
  by_cases e:i=0
  · subst i;exact congrArg Sum.inl h1
  · have h:=bitOne cert hi e
    subst i;exact congrArg Sum.inr h2
theorem pairFromGraphPA (cert:Cert) {α:Type u} {β:Type v} (p q:α×β)
    (h:∀ i:Nat,i<2→pairCell p i=pairCell q i) : p=q := by
  have e0:=h 0 (Nat.lt_trans (order01 cert) (Nat.lt_succ_self 1))
  have e1:=h 1 (Nat.lt_succ_self 1)
  exact Prod.ext (Sum.inl.inj e0) (Sum.inr.inj e1)
theorem pairFromComponentsPA (cert:Cert) {α:Type u} {β:Type v} (p q:α×β) (h1:p.1=q.1) (h2:p.2=q.2) : p=q :=
  pairFromGraphPA cert p q (pairCellEqPA cert p q h1 h2)
theorem pairEqPA (cert:Cert) {α:Type u} {β:Type v} (p q:α×β) : p=q↔p.1=q.1∧p.2=q.2 := by
  constructor
  · intro h
    have he:∀ i:Nat,pairCell p i=pairCell q i:=fun i=>congrArg (fun t=>pairCell t i) h
    exact ⟨Sum.inl.inj (he 0),Sum.inr.inj (he 1)⟩
  · intro h;exact pairFromComponentsPA cert p q h.1 h.2
theorem pairEtaPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) : (p.1,p.2)=p :=
  pairFromComponentsPA cert _ _ rfl rfl
theorem pairForallPA (cert:Cert) {α:Type u} {β:Type v} (p:α→β→Prop) :
    (∀ x:α×β,p x.1 x.2)↔∀ a b,p a b := by
  constructor
  · intro h a b
    exact h (a,b)
  · intro h x
    have e:=pairEtaPA cert x
    exact e ▸ h x.1 x.2
theorem pairExistsPA (cert:Cert) {α:Type u} {β:Type v} (p:α→β→Prop) :
    (∃ x:α×β,p x.1 x.2)↔∃ a b,p a b := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x.1,x.2,h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨(a,b),pairEtaPA cert (a,b) ▸ h⟩
theorem pairMapPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) (p:α×β) :
    Prod.map f g p=(f p.1,g p.2) := pairFromComponentsPA cert _ _ rfl rfl
theorem pairSwapInvPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) : p.swap.swap=p := pairFromComponentsPA cert _ _ rfl rfl
theorem pairSwapIffPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) (q:β×α) :
    p.swap=q↔p=q.swap := by
  constructor
  · intro h;exact (pairSwapInvPA cert p).symm.trans (congrArg Prod.swap h)
  · intro h;exact (congrArg Prod.swap h).trans (pairSwapInvPA cert q)
theorem pairSwapInjPA (cert:Cert) {α:Type u} {β:Type v} : Function.Injective (@Prod.swap α β) := by
  intro p q h
  exact (pairSwapInvPA cert p).symm.trans ((congrArg Prod.swap h).trans (pairSwapInvPA cert q))
theorem pairSwapSurjPA (cert:Cert) {α:Type u} {β:Type v} : Function.Surjective (@Prod.swap α β) :=
  fun q=>⟨q.swap,pairSwapInvPA cert q⟩
theorem pairFstSurjPA (cert:Cert) {α:Type u} {β:Type v} [Nonempty β] : Function.Surjective (@Prod.fst α β) := by
  intro a
  obtain ⟨b⟩:=show Nonempty β from inferInstance
  exact ⟨(a,b),congrArg Prod.fst (pairEtaPA cert (a,b))⟩
theorem pairSndSurjPA (cert:Cert) {α:Type u} {β:Type v} [Nonempty α] : Function.Surjective (@Prod.snd α β) := by
  intro b
  obtain ⟨a⟩:=show Nonempty α from inferInstance
  exact ⟨(a,b),congrArg Prod.snd (pairEtaPA cert (a,b))⟩
theorem pairFstInjPA (cert:Cert) {α:Type u} {β:Type v} [Subsingleton β] :
    Function.Injective (@Prod.fst α β) := fun p q h=>pairFromComponentsPA cert p q h (Subsingleton.elim _ _)
theorem pairSndInjPA (cert:Cert) {α:Type u} {β:Type v} [Subsingleton α] :
    Function.Injective (@Prod.snd α β) := fun p q h=>pairFromComponentsPA cert p q (Subsingleton.elim _ _) h
theorem pairFstEqIffPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) (a:α) : p.1=a↔p=(a,p.2) := by
  constructor
  · intro h;exact pairFromComponentsPA cert _ _ h rfl
  · intro h;exact (pairEqPA cert p (a,p.2)).mp h |>.1
theorem pairSndEqIffPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) (b:β) : p.2=b↔p=(p.1,b) := by
  constructor
  · intro h;exact pairFromComponentsPA cert _ _ rfl h
  · intro h;exact (pairEqPA cert p (p.1,b)).mp h |>.2
theorem pairSwapSemiconjPA (cert:Cert) {α:Type u} {β:Type v} (f:α→α) (g:β→β) :
    Function.Semiconj Prod.swap (Prod.map f g) (Prod.map g f) := by
  intro p
  exact pairFromComponentsPA cert _ _ rfl rfl
end Peanlib.ScopeProdPair
