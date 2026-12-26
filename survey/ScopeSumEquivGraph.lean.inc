namespace Peanlib.ScopeSumEquiv
open Peanlib.SumBasicExact Peanlib.ScopeOptionResidual Peanlib.ScopeProdEquiv
universe u v w z
theorem forwardViaInversePA {α:Type u} {β:Type v} (e:α≃β) (x:α) (y:β) (h:e.invFun y=x) : e.toFun x=y := (congrArg e.toFun h).symm.trans (e.right_inv y)
theorem inverseViaForwardPA {α:Type u} {β:Type v} (e:α≃β) (x:α) (y:β) (h:e.toFun x=y) : e.invFun y=x := (congrArg e.invFun h).symm.trans (e.left_inv x)
def assocForwardCF {α:Type u} {β:Type v} {γ:Type w} : (α⊕β)⊕γ→α⊕(β⊕γ) := Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
def assocBackCF {α:Type u} {β:Type v} {γ:Type w} : α⊕(β⊕γ)→(α⊕β)⊕γ := Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)
theorem assocLeftPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (x:(α⊕β)⊕γ) : assocBackCF (assocForwardCF x)=x := by
  rcases caseTag c x with ⟨a,h⟩|⟨b,h⟩
  · subst x;rcases caseTag c a with ⟨a,h⟩|⟨b,h⟩ <;> subst_vars <;> rfl
  · subst x;rfl
theorem assocRightPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (x:α⊕(β⊕γ)) : assocForwardCF (assocBackCF x)=x := by
  rcases caseTag c x with ⟨a,h⟩|⟨b,h⟩
  · subst x;rfl
  · subst x;rcases caseTag c b with ⟨a,h⟩|⟨b,h⟩ <;> subst_vars <;> rfl
def sumAssocCF (c:Cert) (α:Type u) (β:Type v) (γ:Type w) : (α⊕β)⊕γ≃α⊕(β⊕γ) := ⟨assocForwardCF,assocBackCF,assocLeftPA c,assocRightPA c⟩
def sumProdForwardCF {α:Type u} {β:Type v} {γ:Type w} (p:(α⊕β)×γ) : (α×γ)⊕(β×γ) := p.1.map (fun a=>(a,p.2)) (fun b=>(b,p.2))
def sumProdBackCF {α:Type u} {β:Type v} {γ:Type w} (p:(α×γ)⊕(β×γ)) : (α⊕β)×γ := p.elim (Prod.map Sum.inl id) (Prod.map Sum.inr id)
theorem sumProdLeftPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (p:(α⊕β)×γ) : sumProdBackCF (sumProdForwardCF p)=p := by
  cases p with
  | mk s g=>rcases caseTag c s with ⟨a,h⟩|⟨b,h⟩ <;> subst s <;> rfl
theorem sumProdRightPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (p:(α×γ)⊕(β×γ)) : sumProdForwardCF (sumProdBackCF p)=p := by
  rcases caseTag c p with ⟨a,h⟩|⟨b,h⟩ <;> subst p <;> rfl
def sumProdCF (c:Cert) (α:Type u) (β:Type v) (γ:Type w) : (α⊕β)×γ≃(α×γ)⊕(β×γ) := ⟨sumProdForwardCF,sumProdBackCF,sumProdLeftPA c,sumProdRightPA c⟩
def prodSumForwardCF {α:Type u} {β:Type v} {γ:Type w} (p:α×(β⊕γ)) : (α×β)⊕(α×γ) := p.2.map (fun b=>(p.1,b)) (fun g=>(p.1,g))
def prodSumBackCF {α:Type u} {β:Type v} {γ:Type w} (p:(α×β)⊕(α×γ)) : α×(β⊕γ) := p.elim (Prod.map id Sum.inl) (Prod.map id Sum.inr)
theorem prodSumLeftPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (p:α×(β⊕γ)) : prodSumBackCF (prodSumForwardCF p)=p := by
  cases p with
  | mk a s=>rcases caseTag c s with ⟨b,h⟩|⟨g,h⟩ <;> subst s <;> rfl
theorem prodSumRightPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (p:(α×β)⊕(α×γ)) : prodSumForwardCF (prodSumBackCF p)=p := by
  rcases caseTag c p with ⟨b,h⟩|⟨g,h⟩ <;> subst p <;> rfl
def prodSumCF (c:Cert) (α:Type u) (β:Type v) (γ:Type w) : α×(β⊕γ)≃(α×β)⊕(α×γ) := ⟨prodSumForwardCF,prodSumBackCF,prodSumLeftPA c,prodSumRightPA c⟩
def optSumForwardCF {α:Type u} : Option α→α⊕PUnit.{v+1} := fun o=>o.elim (Sum.inr PUnit.unit) Sum.inl
def optSumBackCF {α:Type u} : α⊕PUnit.{v+1}→Option α := fun s=>s.elim some (fun _=>none)
theorem optSumLeftPA (c:Cert) {α:Type u} (x:Option α) : optSumBackCF  (optSumForwardCF  x)=x := by
  rcases oCases c x with h|⟨a,h⟩ <;> subst x <;> rfl
theorem optSumRightPA (c:Cert) {α:Type u} (x:α⊕PUnit.{v+1}) : optSumForwardCF (optSumBackCF x)=x := by
  rcases caseTag c x with ⟨a,h⟩|⟨b,h⟩ <;> subst x <;> rfl
def optSumCF (c:Cert) (α:Type u) : Option α≃α⊕PUnit.{v+1} := ⟨optSumForwardCF,optSumBackCF,optSumLeftPA c,optSumRightPA c⟩
def sumComplForwardCF {α:Type u} (p:α→Prop) : {a // p a}⊕{a // ¬p a}→α := Sum.elim Subtype.val Subtype.val
def sumComplBackCF {α:Type u} (p:α→Prop) [DecidablePred p] (a:α) : {a // p a}⊕{a // ¬p a} := if h:p a then Sum.inl ⟨a,h⟩ else Sum.inr ⟨a,h⟩
theorem sumComplLeftPA (c:Cert) {α:Type u} (p:α→Prop) [DecidablePred p] (x:{a // p a}⊕{a // ¬p a}) : sumComplBackCF p (sumComplForwardCF p x)=x := by
  rcases caseTag c x with ⟨a,h⟩|⟨b,h⟩
  · subst x;change sumComplBackCF p a.1=Sum.inl a;unfold sumComplBackCF;rw [dif_pos a.2]
  · subst x;change sumComplBackCF p b.1=Sum.inr b;unfold sumComplBackCF;rw [dif_neg b.2]
theorem sumComplRightPA (c:Cert) {α:Type u} (p:α→Prop) [DecidablePred p] (a:α) : sumComplForwardCF p (sumComplBackCF p a)=a := by
  rcases caseTag c (sumComplBackCF p a) with ⟨x,h⟩|⟨x,h⟩
  · by_cases ha:p a
    · have h0:=h
      unfold sumComplBackCF at h0;rw [dif_pos ha] at h0
      exact (congrArg (sumComplForwardCF p) h).trans (congrArg Subtype.val (Sum.inl.inj h0)).symm
    · unfold sumComplBackCF at h;rw [dif_neg ha] at h;exact False.elim (distinct c (congrArg tag h).symm)
  · by_cases ha:p a
    · unfold sumComplBackCF at h;rw [dif_pos ha] at h;exact False.elim (distinct c (congrArg tag h))
    · have h0:=h
      unfold sumComplBackCF at h0;rw [dif_neg ha] at h0
      exact (congrArg (sumComplForwardCF p) h).trans (congrArg Subtype.val (Sum.inr.inj h0)).symm
def sumComplCF (c:Cert) {α:Type u} (p:α→Prop) [DecidablePred p] : {a // p a}⊕{a // ¬p a}≃α := ⟨sumComplForwardCF p,sumComplBackCF p,sumComplLeftPA c p,sumComplRightPA c p⟩
end Peanlib.ScopeSumEquiv
