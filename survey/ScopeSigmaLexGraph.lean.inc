namespace Peanlib.ScopeSigmaLex
open Peanlib.SumBasicExact Peanlib.ScopeSigmaPair
universe u v
def tagged {α:Type u} {β:α→Type v} (r:α→α→Prop) (s:∀ i,β i→β i→Prop) (p q:Sigma β) : Prop :=
  ∃ k:Nat,k<2 ∧ (k=0 → r p.1 q.1) ∧ (k=1 → ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2)
theorem lexToTag (c:Cert) {α:Type u} {β:α→Type v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:Sigma β} (h:Sigma.Lex r s p q) : tagged r s p q := by
  cases h with
  | left _ _ h=>exact ⟨0,Nat.lt_trans (order01 c) (Nat.lt_succ_self 1),fun _=>h,fun e=>False.elim (distinct c e)⟩
  | right _ _ h=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct c e.symm),fun _=>⟨rfl,h⟩⟩
theorem lexDecode {α:Type u} {β:α→Type v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:Sigma β}
    (h:r p.1 q.1 ∨ ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2) : Sigma.Lex r s p q := by
  cases p with
  | mk i a=>
    cases q with
    | mk j b=>
      cases h with
      | inl h=>exact .left a b h
      | inr h=>obtain ⟨e,h⟩:=h;change i=j at e;subst j;exact .right a b h
theorem lexIffPA (c:Cert) {α:Type u} {β:α→Type v} (r:α→α→Prop) (s:∀ i,β i→β i→Prop) (p q:Sigma β) :
    Sigma.Lex r s p q ↔ r p.1 q.1 ∨ ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2 := by
  constructor
  · intro h
    obtain ⟨k,hk,h0,h1⟩:=lexToTag c h
    by_cases e:k=0
    · exact Or.inl (h0 e)
    · exact Or.inr (h1 (bitOne c hk e))
  · intro h
    have ht:tagged r s p q:=by
      cases h with
      | inl h=>exact ⟨0,Nat.lt_trans (order01 c) (Nat.lt_succ_self 1),fun _=>h,fun e=>False.elim (distinct c e)⟩
      | inr h=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct c e.symm),fun _=>h⟩
    obtain ⟨k,hk,h0,h1⟩:=ht
    by_cases e:k=0
    · exact lexDecode (Or.inl (h0 e))
    · exact lexDecode (Or.inr (h1 (bitOne c hk e)))
theorem rebuilt (c:Cert) {α:Type u} {β:α→Type v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:Sigma β} (h:Sigma.Lex r s p q) : Sigma.Lex r s p q := (lexIffPA c r s p q).mpr ((lexIffPA c r s p q).mp h)
def ptagged {α:Sort u} {β:α→Sort v} (r:α→α→Prop) (s:∀ i,β i→β i→Prop) (p q:PSigma β) : Prop :=
  ∃ k:Nat,k<2 ∧ (k=0 → r p.1 q.1) ∧ (k=1 → ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2)
theorem pLexToTag (c:Cert) {α:Sort u} {β:α→Sort v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:PSigma β} (h:PSigma.Lex r s p q) : ptagged r s p q := by
  cases h with
  | left _ _ h=>exact ⟨0,Nat.lt_trans (order01 c) (Nat.lt_succ_self 1),fun _=>h,fun e=>False.elim (distinct c e)⟩
  | right _ h=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct c e.symm),fun _=>⟨rfl,h⟩⟩
theorem pLexDecode {α:Sort u} {β:α→Sort v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:PSigma β}
    (h:r p.1 q.1 ∨ ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2) : PSigma.Lex r s p q := by
  cases p with
  | mk i a=>
    cases q with
    | mk j b=>
      cases h with
      | inl h=>exact .left a b h
      | inr h=>obtain ⟨e,h⟩:=h;change i=j at e;subst j;exact .right _ h
theorem pLexIffPA (c:Cert) {α:Sort u} {β:α→Sort v} (r:α→α→Prop) (s:∀ i,β i→β i→Prop) (p q:PSigma β) :
    PSigma.Lex r s p q ↔ r p.1 q.1 ∨ ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2 := by
  constructor
  · intro h
    obtain ⟨k,hk,h0,h1⟩:=pLexToTag c h
    by_cases e:k=0
    · exact Or.inl (h0 e)
    · exact Or.inr (h1 (bitOne c hk e))
  · intro h
    have ht:ptagged r s p q:=by
      cases h with
      | inl h=>exact ⟨0,Nat.lt_trans (order01 c) (Nat.lt_succ_self 1),fun _=>h,fun e=>False.elim (distinct c e)⟩
      | inr h=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct c e.symm),fun _=>h⟩
    obtain ⟨k,hk,h0,h1⟩:=ht
    by_cases e:k=0
    · exact pLexDecode (Or.inl (h0 e))
    · exact pLexDecode (Or.inr (h1 (bitOne c hk e)))
theorem pRebuilt (c:Cert) {α:Sort u} {β:α→Sort v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:PSigma β} (h:PSigma.Lex r s p q) : PSigma.Lex r s p q := (pLexIffPA c r s p q).mpr ((pLexIffPA c r s p q).mp h)
end Peanlib.ScopeSigmaLex
