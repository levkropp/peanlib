
namespace Peanlib.ScopeProdLex
open Peanlib.SumBasicExact Peanlib.ScopeProdPair
universe u v
def lexTagged {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) (p q:α×β) : Prop :=
  ∃ k:Nat,k<2∧(k=0 → r p.1 q.1)∧(k=1 → p.1=q.1∧s p.2 q.2)
theorem lexToTagPA (cert:Cert) {α:Type u} {β:Type v} {r:α → α → Prop} {s:β → β → Prop} {p q:α×β}
    (h:Prod.Lex r s p q) : lexTagged r s p q := by
  cases h with
  | left _ _ hr=>exact ⟨0,Nat.lt_trans (order01 cert) (Nat.lt_succ_self 1),fun _=>hr,fun e=>False.elim (distinct cert e)⟩
  | right _ hs=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct cert e.symm),fun _=>⟨rfl,hs⟩⟩
theorem lexFromCaseCF {α:Type u} {β:Type v} {r:α → α → Prop} {s:β → β → Prop} {p q:α×β}
    (h:r p.1 q.1∨p.1=q.1∧s p.2 q.2) : Prod.Lex r s p q := by
  cases p with
  | mk a b=>
    cases q with
    | mk c d=>
      cases h with
      | inl h=>exact .left _ _ h
      | inr h=>obtain ⟨e,h⟩:=h;change a=c at e;subst c;exact .right _ h
theorem lexIffPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) (p q:α×β) :
    Prod.Lex r s p q↔r p.1 q.1∨p.1=q.1∧s p.2 q.2 := by
  constructor
  · intro h
    obtain ⟨k,hk,h0,h1⟩:=lexToTagPA cert h
    by_cases e:k=0
    · exact Or.inl (h0 e)
    · exact Or.inr (h1 (bitOne cert hk e))
  · intro h
    have htag:lexTagged r s p q:=by
      cases h with
      | inl h=>exact ⟨0,Nat.lt_trans (order01 cert) (Nat.lt_succ_self 1),fun _=>h,fun e=>False.elim (distinct cert e)⟩
      | inr h=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct cert e.symm),fun _=>h⟩
    obtain ⟨k,hk,h0,h1⟩:=htag
    by_cases e:k=0
    · exact lexFromCaseCF (Or.inl (h0 e))
    · exact lexFromCaseCF (Or.inr (h1 (bitOne cert hk e)))
theorem lexReflLeftPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Refl r] (p:α×β) :
    Prod.Lex r s p p := (lexIffPA cert r s p p).mpr (Or.inl (Std.Refl.refl _))
theorem lexReflRightPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Refl s] (p:α×β) :
    Prod.Lex r s p p := (lexIffPA cert r s p p).mpr (Or.inr ⟨rfl,Std.Refl.refl _⟩)
theorem lexIrreflPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Irrefl r] [Std.Irrefl s] :
    Std.Irrefl (Prod.Lex r s) := by
  constructor
  intro p h
  cases (lexIffPA cert r s p p).mp h with
  | inl h=>exact Std.Irrefl.irrefl _ h
  | inr h=>exact Std.Irrefl.irrefl _ h.2
theorem lexTransPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [IsTrans α r] [IsTrans β s] {p q t:α×β}
    (h:Prod.Lex r s p q) (g:Prod.Lex r s q t) : Prod.Lex r s p t := by
  apply (lexIffPA cert r s p t).mpr
  have h:=(lexIffPA cert r s p q).mp h
  have g:=(lexIffPA cert r s q t).mp g
  cases h with
  | inl h=>cases g with
    | inl g=>exact Or.inl (IsTrans.trans _ _ _ h g)
    | inr g=>exact Or.inl (g.1 ▸ h)
  | inr h=>cases g with
    | inl g=>exact Or.inl (h.1.symm ▸ g)
    | inr g=>exact Or.inr ⟨h.1.trans g.1,IsTrans.trans _ _ _ h.2 g.2⟩
theorem lexAntiPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [IsStrictOrder α r] [Std.Antisymm s] :
    Std.Antisymm (Prod.Lex r s) := by
  constructor
  intro p q h g
  have h:=(lexIffPA cert r s p q).mp h
  have g:=(lexIffPA cert r s q p).mp g
  cases h with
  | inl h=>cases g with
    | inl g=>exact False.elim (Std.Irrefl.irrefl _ (IsTrans.trans _ _ _ h g))
    | inr g=>exact False.elim (Std.Irrefl.irrefl _ (g.1 ▸ h))
  | inr h=>cases g with
    | inl g=>exact False.elim (Std.Irrefl.irrefl _ (h.1 ▸ g))
    | inr g=>exact pairFromComponentsPA cert p q h.1 (Std.Antisymm.antisymm _ _ h.2 g.2)
theorem lexTotalLeftPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Total r] :
    Std.Total (Prod.Lex r s) := by
  constructor
  intro p q
  exact (Std.Total.total (r:=r) p.1 q.1).imp (fun h=>(lexIffPA cert r s p q).mpr (Or.inl h)) (fun h=>(lexIffPA cert r s q p).mpr (Or.inl h))
theorem lexTrichotPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Trichotomous r] [Std.Trichotomous s] :
    Std.Trichotomous (Prod.Lex r s) := by
  constructor
  intro p q h g
  have e:p.1=q.1:=Std.Trichotomous.trichotomous _ _
    (fun hp=>h ((lexIffPA cert r s p q).mpr (Or.inl hp)))
    (fun hq=>g ((lexIffPA cert r s q p).mpr (Or.inl hq)))
  have e2:p.2=q.2:=Std.Trichotomous.trichotomous _ _
    (fun hp=>h ((lexIffPA cert r s p q).mpr (Or.inr ⟨e,hp⟩)))
    (fun hq=>g ((lexIffPA cert r s q p).mpr (Or.inr ⟨e.symm,hq⟩)))
  exact pairFromComponentsPA cert p q e e2
theorem lexAsymmPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Asymm r] [Std.Asymm s] :
    Std.Asymm (Prod.Lex r s) := by
  constructor
  intro p q h g
  have h:=(lexIffPA cert r s p q).mp h
  have g:=(lexIffPA cert r s q p).mp g
  cases h with
  | inl h=>cases g with
    | inl g=>exact Std.Asymm.asymm _ _ h g
    | inr g=>
      have e:r p.1 p.1:=g.1 ▸ h
      exact Std.Asymm.asymm _ _ e e
  | inr h=>cases g with
    | inl g=>
      have e:r q.1 q.1:=h.1 ▸ g
      exact Std.Asymm.asymm _ _ e e
    | inr g=>exact Std.Asymm.asymm _ _ h.2 g.2
end Peanlib.ScopeProdLex
