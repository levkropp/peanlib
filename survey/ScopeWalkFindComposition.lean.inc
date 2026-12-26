namespace Peanlib.WalkFindComposition
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkSupportRelations Peanlib.WalkDecompose Peanlib.WalkDropLists
universe u
abbrev Cert := Peanlib.WalkFind.Cert
theorem idxAppendLeftPA (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) (x:α) (h:x∈l) :
    idxCF x (l++r)=idxCF x l := by
  induction l with
  | nil=>cases h
  | cons a l ih=>
    by_cases e:a=x
    · exact (idxConsEqCF x a (l++r) e).trans (idxConsEqCF x a l e).symm
    · exact (idxConsNeCF x a (l++r) e).trans ((congrArg (fun n=>n+1) (ih (memTailNeCF h e))).trans (idxConsNeCF x a l e).symm)
theorem takeAppendLeftCF {α:Type u} (l r:List α) (n:Nat) (h:n≤l.length) :
    (l++r).take n=l.take n := by
  induction l generalizing n with
  | nil=>cases n with | zero=>rfl | succ n=>exact False.elim (Nat.not_succ_le_zero _ h)
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact congrArg (List.cons a) (ih n (Nat.le_of_succ_le_succ h))
theorem firstTakeAppendPA (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) (x:α) (h:x∈l) :
    (l++r).take (idxCF x (l++r)+1)=l.take (idxCF x l+1) := by
  rw [idxAppendLeftPA c l r x h]
  exact takeAppendLeftCF l r _ (idxBoundPA c x l h)
theorem memAppendLeftCF (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b d x:V}
    (p:G.Walk a b) (q:G.Walk b d) (h:x∈p.support) : x∈(p.append q).support :=
  (memSupportAppendPA (walkC c) p q x).mpr (Or.inl h)
theorem takeAppendPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b d x:V}
    (p:G.Walk a b) (q:G.Walk b d) (h:x∈p.support) :
    takeUntilCF (p.append q) x (memAppendLeftCF c p q h)=takeUntilCF p x h := by
  apply walkExtSupportPA (walkC c)
  rw [takeUntilSupportPA c, takeUntilSupportPA c]
  have e:=supportAppendPA (walkC c) p q
  exact (congrArg (fun l=>l.take (idxCF x l+1)) e).trans (firstTakeAppendPA c p.support q.support.tail x h)
theorem memTakeSubsetCF (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b w x:V}
    (p:G.Walk a b) (h:w∈p.support) (hx:x∈(takeUntilCF p w h).support) : x∈p.support :=
  prefixSubsetCF (supportTakePrefixPA c p w h) x hx
theorem takeTakePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b w x:V}
    (p:G.Walk a b) (h:w∈p.support) (hx:x∈(takeUntilCF p w h).support) :
    takeUntilCF (takeUntilCF p w h) x hx=takeUntilCF p x (memTakeSubsetCF c p h hx) := by
  apply walkExtSupportPA (walkC c)
  obtain ⟨r,e⟩:=supportTakePrefixPA c p w h
  exact (takeUntilSupportPA c (takeUntilCF p w h) x hx).trans ((firstTakeAppendPA c (takeUntilCF p w h).support r x hx).symm.trans ((congrArg (fun l=>l.take (idxCF x l+1)) e).trans (takeUntilSupportPA c p x (memTakeSubsetCF c p h hx)).symm))
theorem sndTakePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b x:V}
    (p:G.Walk a b) (h:x∈p.support) (hne:x≠a) :
    (takeUntilCF p x h).snd=p.snd := by
  have ht:1≤(takeUntilCF p x h).length:=by
    rw [takeUntilLenPA c p x h]
    have hz:=idxNotZeroPA c p x h hne
    cases hc:idxCF x p.support with
    | zero=>exact False.elim (hz hc)
    | succ n=>exact Nat.succ_le_succ (Nat.zero_le _)
  exact takeVertPA c p x h 1 ht
theorem takeBeforeHitPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b w x:V}
    (p:G.Walk a b) (hne:x≠w) (h:w∈p.support) (hx:x∈(takeUntilCF p w h).support) :
    w∉(takeUntilCF p x (memTakeSubsetCF c p h hx)).support := by
  let q:=takeUntilCF p w h
  let r:=takeUntilCF p x (memTakeSubsetCF c p h hx)
  have e:takeUntilCF q x hx=r:=takeTakePA c p h hx
  have hlt:r.length<q.length:=Eq.mp (congrArg (fun z=>z.length<q.length) e) (takeLenLtPA c q x hx hne)
  intro hy
  have e':takeUntilCF r w hy=q:=takeTakePA c p (memTakeSubsetCF c p h hx) hy
  have hlt':q.length<r.length:=Eq.mp (congrArg (fun z=>z.length<r.length) e') (takeLenLtPA c r w hy (fun eq=>hne eq.symm))
  exact Nat.lt_irrefl _ (Nat.lt_trans hlt hlt')
end Peanlib.WalkFindComposition
