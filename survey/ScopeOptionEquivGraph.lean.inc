namespace Peanlib.ScopeOptionEquiv
open Peanlib.SumBasicExact Peanlib.ScopeOptionResidual
universe u v w
theorem equivInjCF {α:Type u} {β:Type v} (e:α≃β) {x y:α} (h:e.toFun x=e.toFun y) : x=y := (e.left_inv x).symm.trans ((congrArg e.invFun h).trans (e.left_inv y))
theorem fallbackSomePA (c:Cert) {α:Type u} {β:Type v} (e:Option α≃Option β) (x:α) (h:¬(e.toFun (some x)).isSome) : (e.toFun none).isSome := by
  cases oCases c (e.toFun none) with
  | inl en=>
    cases oCases c (e.toFun (some x)) with
    | inl ex=>exact False.elim (distinct c (congrArg oTag (equivInjCF e (en.trans ex.symm))))
    | inr ex=>obtain ⟨a,ex⟩:=ex;exact False.elim (h (ex.symm ▸ rfl))
  | inr en=>obtain ⟨b,en⟩:=en;exact en.symm ▸ rfl
def removeAuxCF (c:Cert) {α:Type u} {β:Type v} (e:Option α≃Option β) (x:α) : β :=
  if h:(e.toFun (some x)).isSome then (e.toFun (some x)).get h else (e.toFun none).get (fallbackSomePA c e x h)
theorem someGetPA (c:Cert) {α:Type u} (o:Option α) (h:o.isSome) : some (o.get h)=o := by
  rcases oCases c o with en|⟨a,en⟩
  · subst o;exact False.elim (Bool.noConfusion h)
  · subst o;rfl
theorem removeSomePA (c:Cert) {α:Type u} {β:Type v} (e:Option α≃Option β) (x:α) (h:∃ y,e.toFun (some x)=some y) : some (removeAuxCF c e x)=e.toFun (some x) := by
  obtain ⟨b,h⟩:=h
  have hs:(e.toFun (some x)).isSome:=h.symm ▸ rfl
  unfold removeAuxCF
  rw [dif_pos hs]
  exact someGetPA c _ _
theorem removeNonePA (c:Cert) {α:Type u} {β:Type v} (e:Option α≃Option β) (x:α) (h:e.toFun (some x)=none) : some (removeAuxCF c e x)=e.toFun none := by
  have hs:¬(e.toFun (some x)).isSome:=by rw [h];exact Bool.noConfusion
  unfold removeAuxCF
  rw [dif_neg hs]
  exact someGetPA c _ _
theorem removeInvPA (c:Cert) {α:Type u} {β:Type v} (e:Option α≃Option β) (x:α) : removeAuxCF c e.symm (removeAuxCF c e x)=x := by
  apply oSomeInj c
  rcases oCases c (e.toFun (some x)) with h|⟨b,h⟩
  · have he:=removeNonePA c e x h
    have hh:e.invFun (some (removeAuxCF c e x))=none:=(congrArg e.invFun he).trans (e.left_inv none)
    exact (removeNonePA c e.symm _ hh).trans ((congrArg e.invFun h).symm.trans (e.left_inv (some x)))
  · have he:=removeSomePA c e x ⟨b,h⟩
    have hh:e.invFun (some (removeAuxCF c e x))=some x:=(congrArg e.invFun he).trans (e.left_inv (some x))
    exact (removeSomePA c e.symm _ ⟨x,hh⟩).trans hh
def removeEquivCF (c:Cert) {α:Type u} {β:Type v} (e:Option α≃Option β) : α≃β where
  toFun:=removeAuxCF c e
  invFun:=removeAuxCF c e.symm
  left_inv:=removeInvPA c e
  right_inv:=removeInvPA c e.symm
theorem removeIffPA (c:Cert) {α:Type u} {β:Type v} (e:Option α≃Option β) (x:α) : some (removeAuxCF c e x)=e.toFun none ↔ e.invFun none=some x := by
  rcases oCases c (e.toFun (some x)) with h|⟨b,h⟩
  · have he:=removeNonePA c e x h
    have hh:e.invFun none=some x:=(congrArg e.invFun h).symm.trans (e.left_inv (some x))
    exact ⟨fun _=>hh,fun _=>he⟩
  · constructor
    · intro he
      have hh:e.toFun (some x)=e.toFun none:=(removeSomePA c e x ⟨b,h⟩).symm.trans he
      exact False.elim (distinct c (congrArg oTag (equivInjCF e hh)).symm)
    · intro he
      have hh:e.toFun (some x)=none:=(congrArg e.toFun he).symm.trans (e.right_inv none)
      exact False.elim (distinct c (congrArg oTag (hh.symm.trans h)))
theorem optionCongrLeftPA (c:Cert) {α:Type u} {β:Type v} (e:α≃β) (x:Option α) : (x.map e.toFun).map e.invFun=x := by
  rcases oCases c x with h|⟨a,h⟩
  · subst x;rfl
  · subst x;exact congrArg some (e.left_inv a)
def optionCongrCF (c:Cert) {α:Type u} {β:Type v} (e:α≃β) : Option α≃Option β where
  toFun:=Option.map e.toFun
  invFun:=Option.map e.invFun
  left_inv:=optionCongrLeftPA c e
  right_inv:=optionCongrLeftPA c e.symm
theorem optionCongrRemovePA (c:Cert) {α:Type u} {β:Type v} (e:α≃β) : removeEquivCF c (optionCongrCF c e)=e := by
  cases e;rfl
theorem optionCongrInjPA (c:Cert) {α:Type u} {β:Type v} {e f:α≃β} (h:optionCongrCF c e=optionCongrCF c f) : e=f :=
  (optionCongrRemovePA c e).symm.trans ((congrArg (removeEquivCF c) h).trans (optionCongrRemovePA c f))
end Peanlib.ScopeOptionEquiv
