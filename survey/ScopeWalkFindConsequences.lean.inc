namespace Peanlib.WalkFindConsequences
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDropLists Peanlib.WalkDartIndex Peanlib.WalkDecompose Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkNilIndex Peanlib.FunctionIterate Peanlib.ScopeListSum
universe u
abbrev Cert := Peanlib.WalkFind.Cert
theorem idxShiftLePA (c:Cert) (a b:Nat) (h:a≤b) : a+1≤b+1 :=
  Nat.le_of_lt_succ ((nLtIff _ _).mp (idxShift c (b+1) a ((nLtIff _ _).mpr (Nat.lt_succ_of_le h))))
theorem idxMinimalPA (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (i:Nat) (h:i<l.length) (e:l.get ⟨i,h⟩=a) :
    idxCF a l≤i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons b l ih=>
    by_cases he:b=a
    · rw [idxConsEqCF a b l he];exact Nat.zero_le _
    · rw [idxConsNeCF a b l he]
      cases i with
      | zero=>exact False.elim (he e)
      | succ i=>exact idxShiftLePA c _ _ (ih i (Nat.lt_of_succ_lt_succ h) e)
theorem idxStartPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    idxCF a p.support=0 := by
  rw [supportHeadTailCF p]
  exact idxConsEqCF a a p.support.tail rfl
theorem startMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    a∈p.support :=
  Eq.mp (congrArg (fun x=>x∈p.support) p.getVert_zero) (getVertMemPA (walkC c) p 0)
theorem takeLenLePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (takeUntilCF p x h).length≤p.length :=
  (takeUntilLenPA c p x h).symm ▸ idxWalkBoundPA c p x h
theorem dropLenLePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (dropUntilCF p x h).length≤p.length := by
  let i:=idxCF x p.support
  have e:(p.length-i)+i=p.length:=(addComm (arithC (walkC c)) _ i).trans (itSubAddPA (subC (walkC c)) (idxWalkBoundPA c p x h))
  have hb:p.length-i≤p.length:=Eq.mp (congrArg (fun k=>p.length-i≤k) e) (leAddBoundCF (p.length-i) i)
  exact (dropUntilLenPA c p x h).symm ▸ hb
theorem takeLastVertPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    p.getVert (takeUntilCF p x h).length=x :=
  (congrArg p.getVert (takeUntilLenPA c p x h)).trans (getVertIdxPA c p x h)
theorem takeLenLtPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) (hne:x≠b) :
    (takeUntilCF p x h).length<p.length := by
  apply Nat.lt_of_le_of_ne (takeLenLePA c p x h)
  intro eq
  exact hne ((takeLastVertPA c p x h).symm.trans ((congrArg p.getVert eq).trans (walkEndpointPA (walkC c) p p.length (Nat.le_refl _))))
theorem idxNotZeroPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) (hne:x≠a) :
    idxCF x p.support≠0 := by
  intro e
  exact hne ((getVertIdxPA c p x h).symm.trans ((congrArg p.getVert e).trans p.getVert_zero))
theorem dropLenLtPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) (hne:x≠a) :
    (dropUntilCF p x h).length<p.length := by
  let i:=idxCF x p.support
  have hp:0<i:=Nat.pos_of_ne_zero (idxNotZeroPA c p x h hne)
  have e:(p.length-i)+i=p.length:=(addComm (arithC (walkC c)) _ i).trans (itSubAddPA (subC (walkC c)) (idxWalkBoundPA c p x h))
  have r:(p.length-i)+0<(p.length-i)+i:=Nat.add_lt_add_left hp _
  have r':p.length-i<p.length:=Eq.mp (congrArg₂ (fun a b=>a<b) (addZero (arithC (walkC c)) _) e) r
  exact (dropUntilLenPA c p x h).symm ▸ r'
theorem takeVertPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) (n:Nat) (hn:n≤(takeUntilCF p x h).length) :
    (takeUntilCF p x h).getVert n=p.getVert n :=
  (appendVertLeftPA (walkC c) (takeUntilCF p x h) (dropUntilCF p x h) n hn).symm.trans (congrArg (fun p=>p.getVert n) (takeUntilSplitPA c p x h))
theorem takeBeforeNePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) (n:Nat) (hn:n<(takeUntilCF p x h).length) :
    p.getVert n≠x := by
  intro e
  have hp:n≤p.length:=Nat.le_trans (Nat.le_of_lt hn) (takeLenLePA c p x h)
  have hs:=supportBoundPA (walkC c) p n hp
  have hb:=idxMinimalPA c x p.support n hs ((supportReverseGetPA (walkC c) p n hs).trans e)
  exact (Nat.not_lt_of_ge hb) (takeUntilLenPA c p x h ▸ hn)
theorem takeVertEqIffPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) (n:Nat) (hn:n≤(takeUntilCF p x h).length) :
    p.getVert n=x↔n=(takeUntilCF p x h).length := by
  refine ⟨?_,fun e=>(congrArg p.getVert e).trans (takeLastVertPA c p x h)⟩
  intro e
  by_cases h':n=(takeUntilCF p x h).length
  · exact h'
  · exact False.elim (takeBeforeNePA c p x h n (Nat.lt_of_le_of_ne hn h') e)
theorem nilTakePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (takeUntilCF p x h).Nil↔a=x := by
  constructor
  · intro hnil
    have e:=((lenNilCF _).mpr hnil)
    exact p.getVert_zero.symm.trans ((congrArg p.getVert e.symm).trans (takeLastVertPA c p x h))
  · intro e
    subst x
    exact (lenNilCF _).mp ((takeUntilLenPA c p a h).trans (idxStartPA c p))
theorem eqNilCF {V:Type u} {G:SimpleGraph V} {a:V} (p:G.Walk a a) (h:p.Nil) : p=Walk.nil := by cases h;rfl
theorem takeFirstPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:a∈p.support) :
    takeUntilCF p a h=Walk.nil := by
  have e:(takeUntilCF p a h).Nil:=(nilTakePA c p a h).mpr rfl
  exact eqNilCF _ e
theorem dropFirstPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:a∈p.support) :
    dropUntilCF p a h=p := by
  apply walkExtSupportPA (walkC c)
  rw [dropUntilSupportPA c p a h,idxStartPA c p]
  rfl
theorem subwalkTakeUntilPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (takeUntilCF p x h).IsSubwalk p :=
  ⟨Walk.nil,dropUntilCF p x h,(takeUntilSplitPA c p x h).symm⟩
theorem subwalkDropUntilPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (dropUntilCF p x h).IsSubwalk p :=
  ⟨takeUntilCF p x h,Walk.nil,(takeUntilSplitPA c p x h).symm.trans (walkAppendNilPA (walkC c) _).symm⟩
theorem memSupportAppendWitnessPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b x:V} (p:G.Walk a b) :
    x∈p.support↔∃ (q:G.Walk a x) (r:G.Walk x b),p=q.append r := by
  constructor
  · intro h
    obtain ⟨q,r,e⟩:=(nilSubwalkMemPA (walkC c) p).mpr h
    exact ⟨q,r,e.trans (congrArg (fun z=>z.append r) (walkAppendNilPA (walkC c) q))⟩
  · intro h
    obtain ⟨q,r,e⟩:=h
    exact e.symm ▸ (Peanlib.WalkSupportRelations.memSupportAppendPA (walkC c) q r x).mpr (Or.inr (startMemPA c r))
theorem memSupportGetVertWitnessPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b x:V} (p:G.Walk a b) :
    x∈p.support↔∃ n,p.getVert n=x∧n≤p.length := by
  constructor
  · intro h
    obtain ⟨n,hn,e⟩:=listMemIndexCF h
    have hp:n≤p.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun k=>n<k) (walkSupportLengthPA (arithC (walkC c)) p)) hn)
    exact ⟨n,(supportReverseGetPA (walkC c) p n hn).symm.trans e,hp⟩
  · intro h
    obtain ⟨n,e,_⟩:=h
    exact e ▸ getVertMemPA (walkC c) p n
end Peanlib.WalkFindConsequences
