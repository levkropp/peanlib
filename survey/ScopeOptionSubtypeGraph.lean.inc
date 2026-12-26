namespace Peanlib.ScopeOptionSubtype
open Peanlib.SumBasicExact Peanlib.ScopeOptionResidual Peanlib.ScopeOptionEquiv
universe u v
theorem subtypeInvSomePA (c:Cert) {α:Type u} {β:Type v} (x:β) (e:{e:Option α≃β // e.toFun none=x}) (b:{b:β // b≠x}) : (e.1.invFun b.1).isSome := by
  rcases oCases c (e.1.invFun b.1) with h|⟨a,h⟩
  · have hb:b.1=x:=(e.1.right_inv b.1).symm.trans ((congrArg e.1.toFun h).trans e.2)
    exact False.elim (b.2 hb)
  · exact h.symm ▸ rfl
def subtypeInvCF (c:Cert) {α:Type u} {β:Type v} (x:β) (e:{e:Option α≃β // e.toFun none=x}) (b:{b:β // b≠x}) : α :=
  (e.1.invFun b.1).get (subtypeInvSomePA c x e b)
def subtypeSelectCF {α:Type u} {β:Type v} [DecidableEq β] (x:β) (e:α≃{y:β // y≠x}) (b:β) : Option α :=
  if h:b=x then none else some (e.invFun ⟨b,h⟩)
theorem selectPresentPA (c:Cert) {α:Type u} {β:Type v} [DecidableEq β] (x:β) (e:α≃{y:β // y≠x}) (b:β) (hn:b≠x) : subtypeSelectCF x e b=some (e.invFun ⟨b,hn⟩) := by
  have he:oTag (subtypeSelectCF x e b)=1:=by unfold subtypeSelectCF;rw [dif_neg hn];rfl
  rcases oCases c (subtypeSelectCF x e b) with h|⟨a,h⟩
  · exact False.elim (distinct c ((congrArg oTag h).symm.trans he))
  · have hn':subtypeSelectCF x e b=some (e.invFun ⟨b,hn⟩):=by unfold subtypeSelectCF;rw [dif_neg hn]
    exact h.trans (congrArg some (oSomeInj c (h.symm.trans hn')))
theorem selectAbsentPA (c:Cert) {α:Type u} {β:Type v} [DecidableEq β] (x:β) (e:α≃{y:β // y≠x}) : subtypeSelectCF x e x=none := by
  have he:oTag (subtypeSelectCF x e x)=0:=by unfold subtypeSelectCF;rw [dif_pos rfl];rfl
  rcases oCases c (subtypeSelectCF x e x) with h|⟨a,h⟩
  · exact h
  · exact False.elim (distinct c (he.symm.trans (congrArg oTag h)))
end Peanlib.ScopeOptionSubtype
