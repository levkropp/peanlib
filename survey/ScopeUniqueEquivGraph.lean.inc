namespace Peanlib.ScopeUniqueEquiv
open Peanlib.SumBasicExact Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair
universe u v w z
def prodUniqueCF (c:Cert) (α:Type u) (β:Type v) [Unique β] : α×β≃α where
  toFun:=Prod.fst
  invFun:=fun a=>(a,default)
  left_inv:=fun p=>pairFromComponentsPA c _ p rfl (Subsingleton.elim _ _)
  right_inv:=fun _=>rfl
def uniqueProdCF (c:Cert) (α:Type u) (β:Type v) [Unique α] : α×β≃β where
  toFun:=Prod.snd
  invFun:=fun b=>(default,b)
  left_inv:=fun p=>pairFromComponentsPA c _ p (Subsingleton.elim _ _) rfl
  right_inv:=fun _=>rfl
def sigmaUniqueCF (c:Cert) (α:Type u) (β:α→Type v) [∀ a,Unique (β a)] : Sigma β≃α where
  toFun:=Sigma.fst
  invFun:=fun a=>⟨a,default⟩
  left_inv:=fun p=>sigmaFromComponentsPA c _ p rfl (heq_of_eq (Subsingleton.elim _ _))
  right_inv:=fun _=>rfl
def uniqueSigmaCF (c:Cert) {α:Type u} (β:α→Type v) [Unique α] : Sigma β≃β default where
  toFun:=fun p=>(Unique.eq_default p.1).rec p.2
  invFun:=fun b=>⟨default,b⟩
  left_inv:=fun p=>(sigmaTransportPA c (Unique.eq_default p.1) rfl).symm
  right_inv:=fun _=>rfl
def prodCongrCF (c:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (e:α≃β) (f:γ≃δ) : α×γ≃β×δ where
  toFun:=Prod.map e.toFun f.toFun
  invFun:=Prod.map e.invFun f.invFun
  left_inv:=fun p=>pairFromComponentsPA c _ p (e.left_inv p.1) (f.left_inv p.2)
  right_inv:=fun p=>pairFromComponentsPA c _ _ (e.right_inv p.1) (f.right_inv p.2)
def quadSwapForwardCF {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (p:(α×β)×(γ×δ)) : (α×γ)×(β×δ) := ((p.1.1,p.2.1),(p.1.2,p.2.2))
theorem quadSwapInvPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (p:(α×β)×(γ×δ)) : quadSwapForwardCF (quadSwapForwardCF p)=p := pairFromComponentsPA c _ _ (pairEtaPA c p.1) (pairEtaPA c p.2)
def quadSwapCF (c:Cert) (α:Type u) (β:Type v) (γ:Type w) (δ:Type z) : (α×β)×(γ×δ)≃(α×γ)×(β×δ) := ⟨quadSwapForwardCF,quadSwapForwardCF,quadSwapInvPA c,quadSwapInvPA c⟩
end Peanlib.ScopeUniqueEquiv
