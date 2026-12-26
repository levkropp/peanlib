
namespace Peanlib.ScopeProdLexOrder
open Peanlib.SumBasicExact Peanlib.ScopeProdLex Peanlib.ScopeProdPair
universe u v
theorem lexSwapCasePA (cert:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) (p q:α×β) :
    Prod.Lex r s q p↔r q.1 p.1∨p.1=q.1∧s q.2 p.2 := by
  constructor
  · intro h
    cases (lexIffPA cert r s q p).mp h with
    | inl h=>exact Or.inl h
    | inr h=>exact Or.inr ⟨h.1.symm,h.2⟩
  · intro h
    apply (lexIffPA cert r s q p).mpr
    cases h with
    | inl h=>exact Or.inl h
    | inr h=>exact Or.inr ⟨h.1.symm,h.2⟩
theorem lexFstMonoPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [LE β] (p q:α×β)
    (h:Prod.Lex (·<·) (·≤·) p q) : p.1≤q.1 := by
  cases (lexIffPA cert (·<·) (·≤·) p q).mp h with
  | inl h=>exact (Preorder.lt_iff_le_not_ge _ _).mp h |>.1
  | inr h=>exact h.1 ▸ Preorder.le_refl p.1
theorem lexWCovFstPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] (p q:α×β)
    (h:Prod.Lex (·<·) (·≤·) p q∧∀ z:α×β,Prod.Lex (·<·) (·<·) p z→¬Prod.Lex (·<·) (·<·) z q) :
    p.1≤q.1∧∀ c:α,p.1<c→¬c<q.1 := by
  refine ⟨lexFstMonoPA cert p q h.1,?_⟩
  intro c hp hq
  exact h.2 (c,p.2) ((lexIffPA cert _ _ p (c,p.2)).mpr (Or.inl hp)) ((lexIffPA cert _ _ (c,p.2) q).mpr (Or.inl hq))
theorem lexDensePA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [DenselyOrdered α] [DenselyOrdered β] :
    DenselyOrdered (Lex (α×β)) := by
  constructor
  intro p q h
  change ∃ z:α×β,Prod.Lex (·<·) (·<·) p z∧Prod.Lex (·<·) (·<·) z q
  cases (lexIffPA cert (·<·) (·<·) p q).mp h with
  | inl h=>
    obtain ⟨c,h1,h2⟩:=DenselyOrdered.dense _ _ h
    exact ⟨(c,p.2),(lexIffPA cert _ _ p _).mpr (Or.inl h1),(lexIffPA cert _ _ _ q).mpr (Or.inl h2)⟩
  | inr h=>
    obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ h.2
    exact ⟨(p.1,d),(lexIffPA cert _ _ p _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA cert _ _ _ q).mpr (Or.inr ⟨h.1,h2⟩)⟩
theorem lexDenseMinPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder β] [DenselyOrdered β] :
    DenselyOrdered (Lex (α×β)) := by
  constructor
  intro p q h
  change ∃ z:α×β,Prod.Lex (·<·) (·<·) p z∧Prod.Lex (·<·) (·<·) z q
  cases (lexIffPA cert (·<·) (·<·) p q).mp h with
  | inl h=>
    obtain ⟨d,hd⟩:=NoMinOrder.exists_lt q.2
    exact ⟨(q.1,d),(lexIffPA cert _ _ p _).mpr (Or.inl h),(lexIffPA cert _ _ _ q).mpr (Or.inr ⟨rfl,hd⟩)⟩
  | inr h=>
    obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ h.2
    exact ⟨(p.1,d),(lexIffPA cert _ _ p _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA cert _ _ _ q).mpr (Or.inr ⟨h.1,h2⟩)⟩
theorem lexDenseMaxPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder β] [DenselyOrdered β] :
    DenselyOrdered (Lex (α×β)) := by
  constructor
  intro p q h
  change ∃ z:α×β,Prod.Lex (·<·) (·<·) p z∧Prod.Lex (·<·) (·<·) z q
  cases (lexIffPA cert (·<·) (·<·) p q).mp h with
  | inl h=>
    obtain ⟨d,hd⟩:=NoMaxOrder.exists_gt p.2
    exact ⟨(p.1,d),(lexIffPA cert _ _ p _).mpr (Or.inr ⟨rfl,hd⟩),(lexIffPA cert _ _ _ q).mpr (Or.inl h)⟩
  | inr h=>
    obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ h.2
    exact ⟨(p.1,d),(lexIffPA cert _ _ p _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA cert _ _ _ q).mpr (Or.inr ⟨h.1,h2⟩)⟩
theorem lexNoMinLeftPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder α] :
    NoMinOrder (Lex (α×β)) := by
  constructor
  intro p
  change ∃ q:α×β,Prod.Lex (·<·) (·<·) q p
  obtain ⟨a,h⟩:=NoMinOrder.exists_lt p.1
  exact ⟨(a,p.2),(lexIffPA cert _ _ _ p).mpr (Or.inl h)⟩
theorem lexNoMaxLeftPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder α] :
    NoMaxOrder (Lex (α×β)) := by
  constructor
  intro p
  change ∃ q:α×β,Prod.Lex (·<·) (·<·) p q
  obtain ⟨a,h⟩:=NoMaxOrder.exists_gt p.1
  exact ⟨(a,p.2),(lexIffPA cert _ _ p _).mpr (Or.inl h)⟩
theorem lexNoMinRightPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder β] :
    NoMinOrder (Lex (α×β)) := by
  constructor
  intro p
  change ∃ q:α×β,Prod.Lex (·<·) (·<·) q p
  obtain ⟨b,h⟩:=NoMinOrder.exists_lt p.2
  exact ⟨(p.1,b),(lexIffPA cert _ _ _ p).mpr (Or.inr ⟨rfl,h⟩)⟩
theorem lexNoMaxRightPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder β] :
    NoMaxOrder (Lex (α×β)) := by
  constructor
  intro p
  change ∃ q:α×β,Prod.Lex (·<·) (·<·) p q
  obtain ⟨b,h⟩:=NoMaxOrder.exists_gt p.2
  exact ⟨(p.1,b),(lexIffPA cert _ _ p _).mpr (Or.inr ⟨rfl,h⟩)⟩
end Peanlib.ScopeProdLexOrder
