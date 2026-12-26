namespace Peanlib.WalkCycleIndex
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkEndDarts Peanlib.WalkNilIndex Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkPathFinite Peanlib.WalkPathDecompose Peanlib.WalkPathIndex Peanlib.WalkSupportRelations Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkFind.Cert
theorem cycleNotNilCF {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle) : ¬p.Nil :=
  fun hp=>h.ne_nil (eqNilCF p hp)
theorem cycleTailPathPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle) : p.tail.IsPath := by
  have he:(p.tail).edges=p.edges.drop 1:=edgesDropPA (walkC c) p 1
  exact ⟨⟨Eq.mpr (congrArg List.Nodup he) (nodupDropCF p.edges 1 h.isTrail.edges_nodup)⟩,
    Eq.mpr (congrArg List.Nodup (supportTailPA (walkC c) p (cycleNotNilCF h))) h.support_nodup⟩
theorem cycleTailBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle)
    (i:Nat) (hi:i+1≤p.length) : i≤p.tail.length := by
  have eq:=predAddOnePA (walkC c) p.length (positiveLenCF p (cycleNotNilCF h))
  have hb:i+1≤(p.length-1)+1:=Eq.mpr (congrArg (fun n=>i+1≤n) eq) hi
  exact Eq.mpr (congrArg (fun n=>i≤n) (walkDropLenPA (walkC c) p 1)) (Nat.le_of_succ_le_succ hb)
theorem cycleTailReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} (p:G.Walk a a) (i:Nat) :
    p.tail.getVert i=p.getVert (i+1) :=
  (walkDropVertPA (walkC c) p 1 i).trans (congrArg p.getVert (addComm (arithC (walkC c)) 1 i))
theorem cycleIndexInjPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle)
    (i j:Nat) (hi:1≤i∧i≤p.length) (hj:1≤j∧j≤p.length) (e:p.getVert i=p.getVert j) : i=j := by
  cases i with
  | zero=>exact False.elim (Nat.not_succ_le_zero _ hi.1)
  | succ i=>
    cases j with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ hj.1)
    | succ j=>
      exact congrArg Nat.succ (pathIndexInjPA c (cycleTailPathPA c h) i j (cycleTailBoundPA c h i hi.2) (cycleTailBoundPA c h j hj.2)
        ((cycleTailReadPA c p i).trans (e.trans (cycleTailReadPA c p j).symm)))
theorem cycleEndpointPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle) (i:Nat) (hi:i≤p.length) :
    p.getVert i=a↔i=0∨i=p.length := by
  constructor
  · intro e
    cases i with
    | zero=>exact Or.inl rfl
    | succ i=>exact Or.inr (cycleIndexInjPA c h (i+1) p.length ⟨Nat.succ_le_succ (Nat.zero_le _),hi⟩
        ⟨positiveLenCF p (cycleNotNilCF h),Nat.le_refl _⟩ (e.trans (walkEndpointPA (walkC c) p p.length (Nat.le_refl _)).symm))
  · intro e
    cases e with
    | inl e=>exact e.symm ▸ p.getVert_zero
    | inr e=>exact e.symm ▸ walkEndpointPA (walkC c) p p.length (Nat.le_refl _)
theorem cycleIndexInjBeforePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle)
    (i j:Nat) (hi:i≤p.length-1) (hj:j≤p.length-1) (e:p.getVert i=p.getVert j) : i=j := by
  have hl:=predLtPA (walkC c) p.length (positiveLenCF p (cycleNotNilCF h))
  have hi':i<p.length:=Nat.lt_of_le_of_lt hi hl
  have hj':j<p.length:=Nat.lt_of_le_of_lt hj hl
  cases i with
  | zero=>
    cases ((cycleEndpointPA c h j (Nat.le_of_lt hj')).mp (e.symm.trans p.getVert_zero)) with
    | inl h=>exact h.symm
    | inr h=>exact False.elim (Nat.ne_of_lt hj' h)
  | succ i=>
    cases j with
    | zero=>
      cases ((cycleEndpointPA c h (i+1) (Nat.le_of_lt hi')).mp (e.trans p.getVert_zero)) with
      | inl h=>cases h
      | inr h=>exact False.elim (Nat.ne_of_lt hi' h)
    | succ j=>exact cycleIndexInjPA c h _ _ ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.le_of_lt hi'⟩ ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.le_of_lt hj'⟩ e
theorem nodupOfIndexInjCF {α:Type u} (l:List α)
    (h:∀ i j,∀ hi:i<l.length,∀ hj:j<l.length,l.get ⟨i,hi⟩=l.get ⟨j,hj⟩→i=j) : l.Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    apply List.Pairwise.cons
    · intro b hb e
      obtain ⟨j,hj,eq⟩:=listMemIndexCF hb
      have he:0=j+1:=h 0 (j+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (e.trans eq.symm)
      cases he
    · exact ih (fun i j hi hj e=>Nat.succ.inj (h (i+1) (j+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) e))
theorem cycleTakeStrictPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle)
    (n:Nat) (hn:n<p.length) : (p.take n).IsPath := by
  have hn':n≤p.length-1:=Nat.le_of_lt_succ (Eq.mpr (congrArg (fun z=>n<z) (predAddOnePA (walkC c) p.length (positiveLenCF p (cycleNotNilCF h)))) hn)
  refine ⟨⟨Eq.mpr (congrArg List.Nodup (edgesTakePA (walkC c) p n)) (nodupTakeCF p.edges n h.isTrail.edges_nodup)⟩,?_⟩
  apply nodupOfIndexInjCF
  intro i j hi hj e
  have h1:i≤(p.take n).length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun z=>i<z) (walkSupportLengthPA (arithC (walkC c)) (p.take n))) hi)
  have h2:j≤(p.take n).length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun z=>j<z) (walkSupportLengthPA (arithC (walkC c)) (p.take n))) hj)
  have h3:i≤n:=Nat.le_trans h1 (Eq.mpr (congrArg (fun z=>z≤n) (walkTakeLenPA (walkC c) p n)) (minLeLeftPA (walkC c) n p.length))
  have h4:j≤n:=Nat.le_trans h2 (Eq.mpr (congrArg (fun z=>z≤n) (walkTakeLenPA (walkC c) p n)) (minLeLeftPA (walkC c) n p.length))
  have e1:(p.take n).getVert i=p.getVert i:=(walkTakeVertPA (walkC c) p n i).trans (congrArg p.getVert (minRightPA (walkC c) h3))
  have e2:(p.take n).getVert j=p.getVert j:=(walkTakeVertPA (walkC c) p n j).trans (congrArg p.getVert (minRightPA (walkC c) h4))
  exact cycleIndexInjBeforePA c h i j (Nat.le_trans h3 hn') (Nat.le_trans h4 hn')
    (e1.symm.trans ((supportGetPA (walkC c) (p.take n) i h1).trans (e.trans ((supportGetPA (walkC c) (p.take n) j h2).symm.trans e2))))
theorem cycleDropLastPathPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle) : p.dropLast.IsPath :=
  cycleTakeStrictPA c h _ (predLtPA (walkC c) p.length (positiveLenCF p (cycleNotNilCF h)))
theorem cycleDropPathPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle) (n:Nat) (hn:0<n) : (p.drop n).IsPath :=
  pathNestedDropPA c (cycleTailPathPA c h) hn
theorem pathCopyCF' {V:Type u} {G:SimpleGraph V} {a b x y:V} (p:G.Walk a b) (hp:p.IsPath) (e:a=x) (e':b=y) : (p.copy e e').IsPath := by
  cases e;cases e';exact hp
theorem cycleTakeUntilPathPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a x:V} {p:G.Walk a a} (h:p.IsCycle) (hx:x∈p.support) :
    (takeUntilCF p x hx).IsPath := by
  by_cases eq:x=a
  · cases eq
    exact Eq.mpr (congrArg Walk.IsPath (takeFirstPA c p hx)) nilPathCF
  · have hlt:idxCF x p.support<p.length:=Eq.mp (congrArg (fun n=>n<p.length) (takeUntilLenPA c p x hx)) (takeLenLtPA c p x hx eq)
    have hp:=cycleTakeStrictPA c h _ hlt
    exact Eq.mpr (congrArg Walk.IsPath (takeUntilEqPA c p x hx)) (pathCopyCF' _ hp rfl (getVertIdxPA c p x hx))
end Peanlib.WalkCycleIndex
