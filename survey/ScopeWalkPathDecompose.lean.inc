namespace Peanlib.WalkPathDecompose
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDecompose Peanlib.WalkSupportRelations Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkPathFinite Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkFind.Cert
theorem minMonoPA (c:Cert) (a b k:Nat) (h:a≤b) : min a k≤min b k := by
  cases Nat.le_total b k with
  | inl hh=>exact Eq.mpr (congrArg (fun x=>min a k≤x) (minLeftPA (walkC c) hh)) (Nat.le_trans (minLeLeftPA (walkC c) a k) h)
  | inr hh=>exact Eq.mpr (congrArg (fun x=>min a k≤x) (minRightPA (walkC c) hh)) (minLeRightPA (walkC c) a k)
theorem nodupLaterDropPA (c:Cert) {α:Type u} (l:List α) (a b:Nat) (hle:a≤b) (h:(l.drop a).Nodup) : (l.drop b).Nodup := by
  have e:(l.drop a).drop (b-a)=l.drop b:=(listDropDropPA (walkC c) l a (b-a)).trans (congrArg l.drop (itSubAddPA (subC (walkC c)) hle))
  exact Eq.mp (congrArg List.Nodup e) (nodupDropCF (l.drop a) (b-a) h)
theorem pathNestedDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} {n k:Nat} (h:(p.drop k).IsPath) (hle:k≤n) : (p.drop n).IsPath := by
  have he:(p.edges.drop k).Nodup:=Eq.mp (congrArg List.Nodup (edgesDropPA (walkC c) p k)) h.isTrail.edges_nodup
  have hs:(p.support.drop (min k p.length)).Nodup:=Eq.mp (congrArg List.Nodup (supportDropPA (walkC c) p k)) h.support_nodup
  exact ⟨⟨Eq.mpr (congrArg List.Nodup (edgesDropPA (walkC c) p n)) (nodupLaterDropPA c p.edges k n hle he)⟩,
    Eq.mpr (congrArg List.Nodup (supportDropPA (walkC c) p n)) (nodupLaterDropPA c p.support _ _ (minMonoPA c k n p.length hle) hs)⟩
theorem pathMemAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} {p:G.Walk a b} (hp:p.IsPath) :
    d∈p.support↔∃ (q:G.Walk a d) (r:G.Walk d b),q.IsPath∧r.IsPath∧p=q.append r := by
  constructor
  · intro h
    obtain ⟨q,r,e⟩:=(memSupportAppendWitnessPA c p).mp h
    have hh:=Eq.mp (congrArg Walk.IsPath e) hp
    exact ⟨q,r,pathAppendLeftPA (walkC c) q r hh,pathAppendRightPA (walkC c) q r hh,e⟩
  · intro h
    obtain ⟨q,r,_,_,e⟩:=h
    exact (memSupportAppendWitnessPA c p).mpr ⟨q,r,e⟩
theorem pathAppendDisjointPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} {p:G.Walk a b} {q:G.Walk b d} (hpq:(p.append q).IsPath) :
    p.support.Disjoint q.support.tail :=
  ((nodupAppendCF _ _).mp (Eq.mp (congrArg List.Nodup (supportAppendPA (walkC c) p q)) hpq.support_nodup)).2.2
theorem pathAppendTailDisjointPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} {p:G.Walk a b} {q:G.Walk b d}
    (hpq:(p.append q).IsPath) (hq:¬q.Nil) : p.support.Disjoint q.tail.support :=
  Eq.mpr (congrArg (List.Disjoint p.support) (supportTailPA (walkC c) q hq)) (pathAppendDisjointPA c hpq)
theorem pathAppendNePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} {p:G.Walk a b} {q:G.Walk b d}
    (hpq:(p.append q).IsPath) {x y:V} (hyb:y≠b) (hx:x∈p.support) (hy:y∈q.support) : x≠y := by
  have ht:y∈q.support.tail:=(supportMemHeadOrTailCF q y hy).resolve_left hyb
  intro eq
  cases eq
  exact pathAppendDisjointPA c hpq hx ht
theorem trailFindSplitPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b x:V} {p:G.Walk a b}
    (hp:p.IsTrail) (h:x∈p.support) :
    (takeUntilCF p x h).IsTrail∧(dropUntilCF p x h).IsTrail∧(takeUntilCF p x h).edges.Disjoint (dropUntilCF p x h).edges :=
  (trailAppendPA (walkC c) _ _).mp (Eq.mpr (congrArg Walk.IsTrail (takeUntilSplitPA c p x h)) hp)
theorem pathFindLeftPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b x:V} {p:G.Walk a b}
    (hp:p.IsPath) (h:x∈p.support) : (takeUntilCF p x h).IsPath :=
  pathAppendLeftPA (walkC c) _ _ (Eq.mpr (congrArg Walk.IsPath (takeUntilSplitPA c p x h)) hp)
theorem pathFindRightPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b x:V} {p:G.Walk a b}
    (hp:p.IsPath) (h:x∈p.support) : (dropUntilCF p x h).IsPath :=
  pathAppendRightPA (walkC c) _ _ (Eq.mpr (congrArg Walk.IsPath (takeUntilSplitPA c p x h)) hp)
end Peanlib.WalkPathDecompose
