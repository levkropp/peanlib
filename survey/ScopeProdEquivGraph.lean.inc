namespace Peanlib.ScopeProdEquiv
open Peanlib.SumBasicExact Peanlib.ScopeProdPair
universe u v w z
def fiberTag {α:Type u} [DecidableEq α] (a b:α) : Nat := if b=a then 1 else 0
theorem fiberTagBound {α:Type u} [DecidableEq α] (a b:α) : fiberTag a b<2 := by
  unfold fiberTag
  split
  · exact Nat.lt_succ_self 1
  · exact Nat.zero_lt_succ _
theorem fiberCasesPA (c:Cert) {α:Type u} [DecidableEq α] (a b:α) : b=a ∨ b≠a := by
  by_cases h:fiberTag a b=0
  · apply Or.inr
    intro e
    unfold fiberTag at h
    rw [if_pos e] at h
    exact distinct c h.symm
  · have e:=bitOne c (fiberTagBound a b) h
    apply Or.inl
    by_cases ne:b=a
    · exact ne
    · unfold fiberTag at e
      rw [if_neg ne] at e
      exact False.elim (distinct c e)
def prodExtendCF {α:Type u} {β:Type v} [DecidableEq α] (a:α) (e:β≃β) (p:α×β) : α×β :=
  if p.fst=a then (a,e.toFun p.snd) else p
theorem prodExtendEqPA (c:Cert) {α:Type u} {β:Type v} [DecidableEq α] (a:α) (e:β≃β) (b:β) : prodExtendCF a e (a,b)=(a,e.toFun b) := by
  cases fiberCasesPA c a a with
  | inl h=>unfold prodExtendCF;rw [if_pos h]
  | inr h=>exact False.elim (h rfl)
theorem prodExtendNePA (c:Cert) {α:Type u} {β:Type v} [DecidableEq α] (a a':α) (e:β≃β) (b:β) (hne:a'≠a) : prodExtendCF a e (a',b)=(a',b) := by
  cases fiberCasesPA c a a' with
  | inl h=>exact False.elim (hne h)
  | inr h=>unfold prodExtendCF;rw [if_neg h]
theorem prodExtendChangedPA (c:Cert) {α:Type u} {β:Type v} [DecidableEq α] (a a':α) (e:β≃β) (b:β) (h:prodExtendCF a e (a',b)≠(a',b)) : a'=a := by
  cases fiberCasesPA c a a' with
  | inl h=>exact h
  | inr hn=>exact False.elim (h (prodExtendNePA c a a' e b hn))
theorem prodExtendFstPA (c:Cert) {α:Type u} {β:Type v} [DecidableEq α] (a:α) (e:β≃β) (p:α×β) : (prodExtendCF a e p).fst=p.fst := by
  cases fiberCasesPA c a p.fst with
  | inl he=>unfold prodExtendCF;rw [if_pos he];exact he.symm
  | inr he=>unfold prodExtendCF;rw [if_neg he]
theorem pairCongrLeftInvPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (e:γ→α≃β) (p:α×γ) :
    ((e p.2).invFun ((e p.2).toFun p.1),p.2)=p := pairFromComponentsPA c _ _ ((e p.2).left_inv p.1) rfl
def pairCongrLeftCF (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (e:γ→α≃β) : α×γ≃β×γ where
  toFun:=fun p=>((e p.2).toFun p.1,p.2)
  invFun:=fun p=>((e p.2).invFun p.1,p.2)
  left_inv:=pairCongrLeftInvPA c e
  right_inv:=pairCongrLeftInvPA c (fun g=>(e g).symm)
theorem pairCongrRightInvPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (e:γ→α≃β) (p:γ×α) :
    (p.1,(e p.1).invFun ((e p.1).toFun p.2))=p := pairFromComponentsPA c _ _ rfl ((e p.1).left_inv p.2)
def pairCongrRightCF (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (e:γ→α≃β) : γ×α≃γ×β where
  toFun:=fun p=>(p.1,(e p.1).toFun p.2)
  invFun:=fun p=>(p.1,(e p.1).invFun p.2)
  left_inv:=pairCongrRightInvPA c e
  right_inv:=pairCongrRightInvPA c (fun g=>(e g).symm)
def pairSwapCF (c:Cert) (α:Type u) (β:Type v) : α×β≃β×α where
  toFun:=Prod.swap
  invFun:=Prod.swap
  left_inv:=pairSwapInvPA c
  right_inv:=pairSwapInvPA c
def pairTransCF {α:Type u} {β:Type v} {γ:Type w} (e:α≃β) (f:β≃γ) : α≃γ where
  toFun:=fun a=>f.toFun (e.toFun a)
  invFun:=fun b=>e.invFun (f.invFun b)
  left_inv:=fun a=>(congrArg e.invFun (f.left_inv (e.toFun a))).trans (e.left_inv a)
  right_inv:=fun b=>(congrArg f.toFun (e.right_inv (f.invFun b))).trans (f.right_inv b)
theorem pairLeftCommPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (e:γ→α≃β) :
    pairTransCF (pairCongrLeftCF c e) (pairSwapCF c β γ)=pairTransCF (pairSwapCF c α γ) (pairCongrRightCF c e) := rfl
theorem pairRightCommPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (e:γ→α≃β) :
    pairTransCF (pairCongrRightCF c e) (pairSwapCF c γ β)=pairTransCF (pairSwapCF c γ α) (pairCongrLeftCF c e) := rfl
end Peanlib.ScopeProdEquiv
