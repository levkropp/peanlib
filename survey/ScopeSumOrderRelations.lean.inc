
namespace Peanlib.ScopeSumOrder
open Peanlib.SumBasicExact Peanlib.SumRelationExact
universe u v
theorem liftCrossLR (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} (a:α) (b:β) :
    ¬Sum.LiftRel r s (Sum.inl a) (Sum.inr b) := fun h=>distinct c (liftTag h)
theorem liftCrossRL (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} (a:α) (b:β) :
    ¬Sum.LiftRel r s (Sum.inr b) (Sum.inl a) := fun h=>distinct c (liftTag h).symm
theorem lexTagLe (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} {x y:α⊕β} (h:Sum.Lex r s x y) :
    tag x≤tag y := by
  cases h with
  | inl _=>exact Nat.le_refl _
  | inr _=>exact Nat.le_refl _
  | sep a b=>exact Nat.le_of_lt (order01 c)
theorem lexNoRev (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} (a:α) (b:β) :
    ¬Sum.Lex r s (Sum.inr b) (Sum.inl a):=fun h=>noRevLe c (lexTagLe c h)
theorem liftRebuild (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} {x y:α⊕β} (h:Sum.LiftRel r s x y) :
    Sum.LiftRel r s x y := by
  have eq:=liftTag h
  cases caseTag c x with
  | inl h0=>
    obtain ⟨a,ea⟩:=h0
    obtain ⟨b,eb⟩:=leftDecode c y (eq.symm.trans (congrArg tag ea))
    subst x;subst y
    exact (liftLeftIff c a b).mpr ((liftLeftIff c a b).mp h)
  | inr h0=>
    obtain ⟨a,ea⟩:=h0
    obtain ⟨b,eb⟩:=rightDecode c y (eq.symm.trans (congrArg tag ea))
    subst x;subst y
    exact (liftRightIff c a b).mpr ((liftRightIff c a b).mp h)
theorem orderLiftRefl (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Refl r] [Std.Refl s] :
    Std.Refl (Sum.LiftRel r s) := ⟨liftRefl c r s⟩
theorem orderLiftIrrefl (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Irrefl r] [Std.Irrefl s] :
    Std.Irrefl (Sum.LiftRel r s) := by
  constructor
  intro x h
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · exact Std.Irrefl.irrefl a ((liftLeftIff c a a).mp h)
  · exact Std.Irrefl.irrefl b ((liftRightIff c b b).mp h)
theorem orderLiftTrans (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [IsTrans α r] [IsTrans β s] :
    IsTrans (α⊕β) (Sum.LiftRel r s) := ⟨fun _ _ _=>liftTrans c r s⟩
theorem orderLiftAnti (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Antisymm r] [Std.Antisymm s] :
    Std.Antisymm (Sum.LiftRel r s) := by
  constructor
  intro x y h g
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact congrArg Sum.inl (Std.Antisymm.antisymm a b ((liftLeftIff c a b).mp h) ((liftLeftIff c b a).mp g))
  · exact False.elim (liftCrossLR c a b h)
  · exact False.elim (liftCrossRL c b a h)
  · exact congrArg Sum.inr (Std.Antisymm.antisymm a b ((liftRightIff c a b).mp h) ((liftRightIff c b a).mp g))
theorem orderLexRefl (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Refl r] [Std.Refl s] :
    Std.Refl (Sum.Lex r s) := by
  constructor
  intro x
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · exact .inl (Std.Refl.refl a)
  · exact .inr (Std.Refl.refl b)
theorem orderLexIrrefl (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Irrefl r] [Std.Irrefl s] :
    Std.Irrefl (Sum.Lex r s) := by
  constructor
  intro x h
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · exact Std.Irrefl.irrefl a ((lexLeftIff c a a).mp h)
  · exact Std.Irrefl.irrefl b ((lexRightIff c b b).mp h)
theorem orderLexTrans (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [IsTrans α r] [IsTrans β s] :
    IsTrans (α⊕β) (Sum.Lex r s) := by
  constructor
  intro x y z h g
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> rcases caseTag c z with ⟨d,ed⟩|⟨d,ed⟩ <;> subst x <;> subst y <;> subst z
  · exact .inl (IsTrans.trans a b d ((lexLeftIff c a b).mp h) ((lexLeftIff c b d).mp g))
  · exact .sep _ _
  · exact False.elim (lexNoRev c d b g)
  · exact .sep _ _
  · exact False.elim (lexNoRev c b a h)
  · exact False.elim (lexNoRev c b a h)
  · exact False.elim (lexNoRev c d b g)
  · exact .inr (IsTrans.trans a b d ((lexRightIff c a b).mp h) ((lexRightIff c b d).mp g))
theorem orderLexAnti (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Antisymm r] [Std.Antisymm s] :
    Std.Antisymm (Sum.Lex r s) := by
  constructor
  intro x y h g
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact congrArg Sum.inl (Std.Antisymm.antisymm a b ((lexLeftIff c a b).mp h) ((lexLeftIff c b a).mp g))
  · exact False.elim (lexNoRev c a b g)
  · exact False.elim (lexNoRev c b a h)
  · exact congrArg Sum.inr (Std.Antisymm.antisymm a b ((lexRightIff c a b).mp h) ((lexRightIff c b a).mp g))
theorem orderLexTotal (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Total r] [Std.Total s] :
    Std.Total (Sum.Lex r s) := by
  constructor
  intro x y
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact (Std.Total.total (r:=r) a b).imp Sum.Lex.inl Sum.Lex.inl
  · exact Or.inl (.sep _ _)
  · exact Or.inr (.sep _ _)
  · exact (Std.Total.total (r:=s) a b).imp Sum.Lex.inr Sum.Lex.inr
theorem orderLexTrichot (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Trichotomous r] [Std.Trichotomous s] :
    Std.Trichotomous (Sum.Lex r s) := by
  constructor
  intro x y h g
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact congrArg Sum.inl (Std.Trichotomous.trichotomous a b (fun h0=>h (.inl h0)) (fun h0=>g (.inl h0)))
  · exact False.elim (h (.sep _ _))
  · exact False.elim (g (.sep _ _))
  · exact congrArg Sum.inr (Std.Trichotomous.trichotomous a b (fun h0=>h (.inr h0)) (fun h0=>g (.inr h0)))
theorem orderNoMin (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMinOrder α] [NoMinOrder β] :
    NoMinOrder (α⊕β) := by
  constructor
  intro x
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨a',ha⟩:=NoMinOrder.exists_lt a
    exact ⟨Sum.inl a', (liftLeftIff c a' a).mpr ha⟩
  · obtain ⟨b',hb⟩:=NoMinOrder.exists_lt b
    exact ⟨Sum.inr b', (liftRightIff c b' b).mpr hb⟩
theorem orderNoMax (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMaxOrder α] [NoMaxOrder β] :
    NoMaxOrder (α⊕β) := by
  constructor
  intro x
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨a',ha⟩:=NoMaxOrder.exists_gt a
    exact ⟨Sum.inl a', (liftLeftIff c a a').mpr ha⟩
  · obtain ⟨b',hb⟩:=NoMaxOrder.exists_gt b
    exact ⟨Sum.inr b', (liftRightIff c b b').mpr hb⟩
theorem orderNoMinIff (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] :
    NoMinOrder (α⊕β)↔NoMinOrder α∧NoMinOrder β := by
  constructor
  · intro inst
    let _ : NoMinOrder (α⊕β):=inst
    refine ⟨⟨?_⟩,⟨?_⟩⟩
    · intro a
      obtain ⟨x,h⟩:=NoMinOrder.exists_lt (Sum.inl a:α⊕β)
      obtain ⟨a',e⟩:=leftDecode c x (liftTag h)
      subst x
      exact ⟨a',(liftLeftIff c a' a).mp h⟩
    · intro b
      obtain ⟨x,h⟩:=NoMinOrder.exists_lt (Sum.inr b:α⊕β)
      obtain ⟨b',e⟩:=rightDecode c x (liftTag h)
      subst x
      exact ⟨b',(liftRightIff c b' b).mp h⟩
  · intro h;exact @orderNoMin c α β _ _ h.1 h.2
theorem orderNoMaxIff (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] :
    NoMaxOrder (α⊕β)↔NoMaxOrder α∧NoMaxOrder β := by
  constructor
  · intro inst
    let _ : NoMaxOrder (α⊕β):=inst
    refine ⟨⟨?_⟩,⟨?_⟩⟩
    · intro a
      obtain ⟨x,h⟩:=NoMaxOrder.exists_gt (Sum.inl a:α⊕β)
      obtain ⟨a',e⟩:=leftDecode c x (liftTag h).symm
      subst x
      exact ⟨a',(liftLeftIff c a a').mp h⟩
    · intro b
      obtain ⟨x,h⟩:=NoMaxOrder.exists_gt (Sum.inr b:α⊕β)
      obtain ⟨b',e⟩:=rightDecode c x (liftTag h).symm
      subst x
      exact ⟨b',(liftRightIff c b b').mp h⟩
  · intro h;exact @orderNoMax c α β _ _ h.1 h.2
theorem orderDense (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [DenselyOrdered α] [DenselyOrdered β] :
    DenselyOrdered (α⊕β) := by
  constructor
  intro x y h
  have eq:=liftTag h
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩
  · obtain ⟨a',ea⟩:=leftDecode c y (eq.symm.trans (congrArg tag e))
    subst x;subst y
    obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense a a' ((liftLeftIff c a a').mp h)
    exact ⟨Sum.inl q,.inl h1,.inl h2⟩
  · obtain ⟨b',eb⟩:=rightDecode c y (eq.symm.trans (congrArg tag e))
    subst x;subst y
    obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense b b' ((liftRightIff c b b').mp h)
    exact ⟨Sum.inr q,.inr h1,.inr h2⟩
theorem orderDenseIff (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] :
    DenselyOrdered (α⊕β)↔DenselyOrdered α∧DenselyOrdered β := by
  constructor
  · intro inst
    let _ : DenselyOrdered (α⊕β):=inst
    refine ⟨⟨?_⟩,⟨?_⟩⟩
    · intro a b h
      obtain ⟨x,h1,h2⟩:=DenselyOrdered.dense (Sum.inl a:α⊕β) (Sum.inl b) (Sum.LiftRel.inl h)
      obtain ⟨q,e⟩:=leftDecode c x (liftTag h1).symm
      subst x
      exact ⟨q,(liftLeftIff c a q).mp h1,(liftLeftIff c q b).mp h2⟩
    · intro a b h
      obtain ⟨x,h1,h2⟩:=DenselyOrdered.dense (Sum.inr a:α⊕β) (Sum.inr b) (Sum.LiftRel.inr h)
      obtain ⟨q,e⟩:=rightDecode c x (liftTag h1).symm
      subst x
      exact ⟨q,(liftRightIff c a q).mp h1,(liftRightIff c q b).mp h2⟩
  · intro h;exact @orderDense c α β _ _ h.1 h.2
end Peanlib.ScopeSumOrder
