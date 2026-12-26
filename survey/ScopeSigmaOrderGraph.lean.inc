namespace Peanlib.ScopeSigmaOrder
open Peanlib.SumBasicExact Peanlib.ScopeSigmaLex
universe u v
theorem fiberLePA (c:Cert) {α:Type u} {β:α→Type v} [∀ i, LE (β i)] (p q:Sigma β) :
    Sigma.LE p q ↔ ∃ e:p.1=q.1,e.rec p.2 ≤ q.2 := by
  constructor
  · intro h
    have hl:Sigma.Lex (fun _ _=>False) (fun _=>(·≤·)) p q:=by cases h;exact .right _ _ ‹_›
    cases (lexIffPA c _ _ p q).mp hl with
    | inl h=>exact False.elim h
    | inr h=>exact h
  · intro h
    have hl:Sigma.Lex (fun _ _=>False) (fun _=>(·≤·)) p q:=(lexIffPA c _ _ p q).mpr (Or.inr h)
    cases hl with
    | left _ _ k=>exact False.elim k
    | right _ _ k=>exact .fiber _ _ _ k
theorem fiberLtPA (c:Cert) {α:Type u} {β:α→Type v} [∀ i, LT (β i)] (p q:Sigma β) :
    Sigma.LT p q ↔ ∃ e:p.1=q.1,e.rec p.2 < q.2 := by
  constructor
  · intro h
    have hl:Sigma.Lex (fun _ _=>False) (fun _=>(·<·)) p q:=by cases h;exact .right _ _ ‹_›
    cases (lexIffPA c _ _ p q).mp hl with
    | inl h=>exact False.elim h
    | inr h=>exact h
  · intro h
    have hl:Sigma.Lex (fun _ _=>False) (fun _=>(·<·)) p q:=(lexIffPA c _ _ p q).mpr (Or.inr h)
    cases hl with
    | left _ _ k=>exact False.elim k
    | right _ _ k=>exact .fiber _ _ _ k
end Peanlib.ScopeSigmaOrder
