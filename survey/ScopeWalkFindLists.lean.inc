namespace Peanlib.WalkFindLists
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDropLists Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkDecompose Peanlib.WalkSupportRelations Peanlib.FunctionIterate Peanlib.ScopeListSum
universe u
abbrev Cert := Peanlib.WalkFind.Cert
theorem supportTakePrefixPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (takeUntilCF p x h).support<+:p.support :=
  ⟨p.support.drop (idxCF x p.support+1),(congrArg (fun l=>l++p.support.drop (idxCF x p.support+1)) (takeUntilSupportPA c p x h)).trans (listTakeDropCF _ _)⟩
theorem supportDropSuffixPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (dropUntilCF p x h).support<:+p.support :=
  ⟨p.support.take (idxCF x p.support),(congrArg (List.append (p.support.take (idxCF x p.support))) (dropUntilSupportPA c p x h)).trans (listTakeDropCF _ _)⟩
theorem prefixSubsetCF {α:Type u} {l r:List α} (h:l<+:r) (a:α) (ha:a∈l) : a∈r := by
  obtain ⟨t,e⟩:=h
  exact e ▸ (memAppendCF a l t).mpr (Or.inl ha)
theorem suffixSubsetCF {α:Type u} {l r:List α} (h:l<:+r) (a:α) (ha:a∈l) : a∈r := by
  obtain ⟨s,e⟩:=h
  exact e ▸ (memAppendCF a s l).mpr (Or.inr ha)
theorem splitDartsPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (takeUntilCF p x h).darts++(dropUntilCF p x h).darts=p.darts :=
  (dartsAppendPA (walkC c) _ _).symm.trans (congrArg Walk.darts (takeUntilSplitPA c p x h))
theorem splitEdgesPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (takeUntilCF p x h).edges++(dropUntilCF p x h).edges=p.edges :=
  (edgesAppendPA (walkC c) _ _).symm.trans (congrArg Walk.edges (takeUntilSplitPA c p x h))
theorem dartsTakePrefixPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (takeUntilCF p x h).darts<+:p.darts := ⟨_,splitDartsPA c p x h⟩
theorem dartsDropSuffixPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (dropUntilCF p x h).darts<:+p.darts := ⟨_,splitDartsPA c p x h⟩
theorem edgesTakePrefixPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (takeUntilCF p x h).edges<+:p.edges := ⟨_,splitEdgesPA c p x h⟩
theorem edgesDropSuffixPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (dropUntilCF p x h).edges<:+p.edges := ⟨_,splitEdgesPA c p x h⟩
def dCount {α:Type u} [DecidableEq α] (a:α) (l:List α) := @List.count α instBEqOfDecidableEq a l
theorem countConsNePA (c:Cert) {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:b≠a) :
    dCount a (b::l)=dCount a l := by
  have he:@BEq.beq α instBEqOfDecidableEq b a=false:=decide_eq_false h
  have e:=@sortCountStep α instBEqOfDecidableEq a b l
  rw [he] at e
  exact e.trans (addLeftZeroPA (arithC (walkC c)) _)
theorem countConsEqCF {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:b=a) :
    dCount a (b::l)=1+dCount a l := by
  have he:@BEq.beq α instBEqOfDecidableEq b a=true:=decide_eq_true h
  have e:=@sortCountStep α instBEqOfDecidableEq a b l
  rw [he] at e
  exact e
theorem countOneAtLastPA (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (n:Nat) (len:l.length=n+1)
    (last:l.get ⟨n,len.symm ▸ Nat.lt_succ_self n⟩=a)
    (before:∀ i, i<n→∀ hi:i<l.length,l.get ⟨i,hi⟩≠a) : dCount a l=1 := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.noConfusion len)
  | cons b l ih=>
    cases n with
    | zero=>
      have e:b=a:=last
      cases l with
      | nil=>exact countConsEqCF a b [] e
      | cons x l=>exact False.elim (Nat.noConfusion (Nat.succ.inj len))
    | succ n=>
      have hne:b≠a:=before 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      rw [countConsNePA c a b l hne]
      have le:l.length=n+1:=Nat.succ.inj len
      refine ih n le last ?_
      intro i hi h'
      exact before (i+1) ((nLtIff _ _).mp (idxShift c n i ((nLtIff _ _).mpr hi))) (Nat.succ_lt_succ h')
theorem takeCountOnePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    dCount x (takeUntilCF p x h).support=1 := by
  let q:=takeUntilCF p x h
  have len:q.support.length=q.length+1:=walkSupportLengthPA (arithC (walkC c)) q
  have hl:q.length<q.support.length:=len.symm ▸ Nat.lt_succ_self q.length
  have hit:q.support.get ⟨q.length,hl⟩=x:=(supportReverseGetPA (walkC c) q q.length hl).trans (walkEndpointPA (walkC c) q q.length (Nat.le_refl _))
  refine countOneAtLastPA c x q.support q.length len hit ?_
  intro i hi h'
  have ee:q.support.get ⟨i,h'⟩=p.getVert i:=(supportReverseGetPA (walkC c) q i h').trans (takeVertPA c p x h i (Nat.le_of_lt hi))
  exact fun eq=>takeBeforeNePA c p x h i hi (ee.symm.trans eq)
end Peanlib.WalkFindLists
