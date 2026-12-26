namespace Peanlib.WalkSupportRelations
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDartTake Peanlib.WalkEndDarts Peanlib.WalkNilIndex Peanlib.WalkAppendDarts
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem memAppendCF {α:Type u} (a:α) (l r:List α) : a∈l++r↔a∈l∨a∈r := by
  induction l with
  | nil=>exact ⟨Or.inr,fun h=>match h with | .inl h=>nomatch h | .inr h=>h⟩
  | cons b l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact Or.inl (List.Mem.head _)
      | tail _ h=>cases ih.mp h with | inl h=>exact Or.inl (List.Mem.tail _ h) | inr h=>exact Or.inr h
    · intro h
      cases h with
      | inl h=>cases h with | head=>exact List.Mem.head _ | tail _ h=>exact List.Mem.tail _ (ih.mpr (Or.inl h))
      | inr h=>exact List.Mem.tail _ (ih.mpr (Or.inr h))
theorem tailSupportAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).support.tail=p.support.tail++q.support.tail := by
  rw [supportAppendPA c p q]
  cases p <;> rfl
theorem memTailSupportAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (x:V) :
    x∈(p.append q).support.tail↔x∈p.support.tail∨x∈q.support.tail := by
  rw [tailSupportAppendPA c p q]
  exact memAppendCF x _ _
theorem tailMemSupportCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support.tail) :
    x∈p.support := by
  rw [supportHeadTailCF p]
  exact List.Mem.tail _ h
theorem supportMemHeadOrTailCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    x=a∨x∈p.support.tail := by
  have hh:x∈a::p.support.tail:=supportHeadTailCF p ▸ h
  cases hh with
  | head=>exact Or.inl rfl
  | tail _ hh=>exact Or.inr hh
theorem memSupportAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (x:V) :
    x∈(p.append q).support↔x∈p.support∨x∈q.support := by
  rw [supportAppendPA c p q]
  constructor
  · intro h
    cases (memAppendCF x _ _).mp h with
    | inl h=>exact Or.inl h
    | inr h=>exact Or.inr (tailMemSupportCF q x h)
  · intro h
    cases h with
    | inl h=>exact (memAppendCF x _ _).mpr (Or.inl h)
    | inr h=>
      cases supportMemHeadOrTailCF q x h with
      | inl h=>
        have hb:b∈p.support:=Eq.mp (congrArg (fun x=>x∈p.support) (walkEndpointPA c p p.length (Nat.le_refl _))) (getVertMemPA c p p.length)
        exact (memAppendCF x _ _).mpr (Or.inl (h.symm ▸ hb))
      | inr h=>exact (memAppendCF x _ _).mpr (Or.inr h)
theorem supportDropLastPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:¬p.Nil) :
    p.dropLast.support=p.support.dropLast := by
  change (p.take (p.length-1)).support=p.support.dropLast
  rw [supportTakePA c,predAddOnePA c p.length (positiveLenCF p h)]
  exact (supportDropLastTakePA c p).symm
theorem supportTailPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:¬p.Nil) :
    p.tail.support=p.support.tail := by
  change (p.drop 1).support=p.support.tail
  rw [supportDropPA c,minLeftPA c (positiveLenCF p h)]
  cases p <;> rfl
theorem dartsDropLastPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.dropLast.darts=p.darts.dropLast := by
  change (p.take (p.length-1)).darts=p.darts.dropLast
  rw [dartsTakePA c,dropLastTakeCF,walkDartsLengthPA (Peanlib.WalkIndex.arithC c) p]
theorem edgesDropLastPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.dropLast.edges=p.edges.dropLast := by
  change (p.take (p.length-1)).edges=p.edges.dropLast
  rw [edgesTakePA c,dropLastTakeCF,walkEdgesLengthPA (Peanlib.WalkIndex.arithC c) p]
end Peanlib.WalkSupportRelations
