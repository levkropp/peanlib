
namespace Peanlib.ScopeSumLexOrder
open Peanlib.SumBasicExact Peanlib.SumRelationExact Peanlib.ScopeSumOrder
universe u v
theorem lexRebuild (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} {x y:α⊕β} (h:Sum.Lex r s x y) :
    Sum.Lex r s x y := by
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact (lexLeftIff c a b).mpr ((lexLeftIff c a b).mp h)
  · exact .sep _ _
  · exact False.elim (lexNoRev c b a h)
  · exact (lexRightIff c a b).mpr ((lexRightIff c a b).mp h)
theorem liftToLexPA (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} {x y:α⊕β} (h:Sum.LiftRel r s x y) :
    Sum.Lex r s x y := by
  have eq:=liftTag h
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩
  · obtain ⟨q,eqy⟩:=leftDecode c y (eq.symm.trans (congrArg tag e))
    subst x;subst y
    exact .inl ((liftLeftIff c a q).mp h)
  · obtain ⟨q,eqy⟩:=rightDecode c y (eq.symm.trans (congrArg tag e))
    subst x;subst y
    exact .inr ((liftRightIff c b q).mp h)
theorem lexNoMin (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMinOrder α] [NoMinOrder β] :
    NoMinOrder (Lex (α⊕β)) := by
  constructor
  intro x
  change ∃ b:α⊕β,Sum.Lex (·<·) (·<·) b x
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨a',ha⟩:=NoMinOrder.exists_lt a
    exact ⟨Sum.inl a', (lexLeftIff c a' a).mpr ha⟩
  · obtain ⟨b',hb⟩:=NoMinOrder.exists_lt b
    exact ⟨Sum.inr b', (lexRightIff c b' b).mpr hb⟩
theorem lexNoMax (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMaxOrder α] [NoMaxOrder β] :
    NoMaxOrder (Lex (α⊕β)) := by
  constructor
  intro x
  change ∃ b:α⊕β,Sum.Lex (·<·) (·<·) x b
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨a',ha⟩:=NoMaxOrder.exists_gt a
    exact ⟨Sum.inl a', (lexLeftIff c a a').mpr ha⟩
  · obtain ⟨b',hb⟩:=NoMaxOrder.exists_gt b
    exact ⟨Sum.inr b', (lexRightIff c b b').mpr hb⟩
theorem lexNoMinNonempty (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMinOrder α] [Nonempty α] :
    NoMinOrder (Lex (α⊕β)) := by
  constructor
  intro x
  change ∃ b:α⊕β,Sum.Lex (·<·) (·<·) b x
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨a',ha⟩:=NoMinOrder.exists_lt a
    exact ⟨Sum.inl a', (lexLeftIff c a' a).mpr ha⟩
  · obtain ⟨a⟩:=show Nonempty α from inferInstance
    exact ⟨Sum.inl a,.sep _ _⟩
theorem lexNoMaxNonempty (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMaxOrder β] [Nonempty β] :
    NoMaxOrder (Lex (α⊕β)) := by
  constructor
  intro x
  change ∃ b:α⊕β,Sum.Lex (·<·) (·<·) x b
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨b⟩:=show Nonempty β from inferInstance
    exact ⟨Sum.inr b,.sep _ _⟩
  · obtain ⟨b',hb⟩:=NoMaxOrder.exists_gt b
    exact ⟨Sum.inr b', (lexRightIff c b b').mpr hb⟩
theorem lexDenseMax (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [DenselyOrdered α] [DenselyOrdered β] [NoMaxOrder α] :
    DenselyOrdered (Lex (α⊕β)) := by
  constructor
  intro x y h
  change ∃ z:α⊕β,Sum.Lex (·<·) (·<·) x z∧Sum.Lex (·<·) (·<·) z y
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense a b ((lexLeftIff c a b).mp h)
    exact ⟨Sum.inl q,.inl h1,.inl h2⟩
  · obtain ⟨q,hq⟩:=NoMaxOrder.exists_gt a
    exact ⟨Sum.inl q,.inl hq,.sep _ _⟩
  · exact False.elim (lexNoRev c b a h)
  · obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense a b ((lexRightIff c a b).mp h)
    exact ⟨Sum.inr q,.inr h1,.inr h2⟩
theorem lexDenseMin (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [DenselyOrdered α] [DenselyOrdered β] [NoMinOrder β] :
    DenselyOrdered (Lex (α⊕β)) := by
  constructor
  intro x y h
  change ∃ z:α⊕β,Sum.Lex (·<·) (·<·) x z∧Sum.Lex (·<·) (·<·) z y
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense a b ((lexLeftIff c a b).mp h)
    exact ⟨Sum.inl q,.inl h1,.inl h2⟩
  · obtain ⟨q,hq⟩:=NoMinOrder.exists_lt b
    exact ⟨Sum.inr q,.sep _ _,.inr hq⟩
  · exact False.elim (lexNoRev c b a h)
  · obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense a b ((lexRightIff c a b).mp h)
    exact ⟨Sum.inr q,.inr h1,.inr h2⟩
theorem lexLeftView (c:Cert) {α:Type u} {β:Type v} (a:α) : (Sum.inl a:α⊕β)=Sum.inl a := by
  obtain ⟨q,e⟩:=leftDecode c (Sum.inl a:α⊕β) rfl
  exact e.trans (congrArg Sum.inl (Sum.inl.inj e).symm)
theorem lexRightView (c:Cert) {α:Type u} {β:Type v} (b:β) : (Sum.inr b:α⊕β)=Sum.inr b := by
  obtain ⟨q,e⟩:=rightDecode c (Sum.inr b:α⊕β) rfl
  exact e.trans (congrArg Sum.inr (Sum.inr.inj e).symm)
end Peanlib.ScopeSumLexOrder
