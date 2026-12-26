namespace Peanlib.ScopeOptionProdEquiv
open Peanlib.SumBasicExact Peanlib.ScopeOptionResidual
universe u v
def optProdForwardCF {α:Type u} {β:Type v} (p:Option α×β) : β⊕(α×β) := p.1.casesOn (Sum.inl p.2) (fun a=>Sum.inr (a,p.2))
def optProdBackCF {α:Type u} {β:Type v} (s:β⊕(α×β)) : Option α×β := s.casesOn (Prod.mk none) (Prod.map some id)
theorem optProdLeftPA (c:Cert) {α:Type u} {β:Type v} (p:Option α×β) : optProdBackCF (optProdForwardCF p)=p := by
  cases p with
  | mk o b=>rcases oCases c o with h|⟨a,h⟩ <;> subst o <;> rfl
theorem optProdRightPA (c:Cert) {α:Type u} {β:Type v} (s:β⊕(α×β)) : optProdForwardCF (optProdBackCF s)=s := by
  rcases caseTag c s with ⟨a,h⟩|⟨b,h⟩ <;> subst s <;> rfl
def optProdCF (c:Cert) (α:Type u) (β:Type v) : Option α×β≃β⊕(α×β) := ⟨optProdForwardCF,optProdBackCF,optProdLeftPA c,optProdRightPA c⟩
end Peanlib.ScopeOptionProdEquiv
