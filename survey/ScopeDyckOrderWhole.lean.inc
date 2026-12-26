namespace Peanlib.ScopeListSum
open DyckStep

def dyckOutsideIter (p:DyckWord) : Nat→DyckWord
  | 0 => p
  | n+1 => dyckOutsideIter (cleanDyckOutside p) n

theorem dyckOutsideIterSucc (p:DyckWord) (n:Nat) : dyckOutsideIter p (n+1)=cleanDyckOutside (dyckOutsideIter p n) := by
  induction n generalizing p with
  | zero=>rfl
  | succ n ih=>exact ih (cleanDyckOutside p)

abbrev DyckOutsideTerminates := ∀ a b n x y,Cell a b 0 x→Cell a b n y→NLe x n→
  (∀ i u v,NLt i n→Cell a b i u→Cell a b (i+1) v→u=0→v=0)→
  (∀ i u v,NLt i n→Cell a b i u→Cell a b (i+1) v→(u=0→False)→NLt v u)→y=0

theorem dyckOutsideTerminal (app:AppendLaw) (len:DyckLengthLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (term:DyckOutsideTerminates) (p:DyckWord) : dyckOutsideIter p p.semilength=cleanDyckZero := by
  apply dyckSemiZeroEq app len
  let fn:=fun i=> (dyckOutsideIter p i).semilength
  let n:=p.semilength
  apply Decidable.byContradiction; intro bad
  apply tableExists app fn (n+1)
  intro a na; apply na; intro b tab
  have first:Cell a b 0 n := tab 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have final:=tab n ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have step0:∀ i u v,NLt i n→Cell a b i u→Cell a b (i+1) v→u=0→v=0 := by
    intro i u v hi hu hv hz
    have ilt: i<n := (nLtIff _ _).mp hi
    have ub:=cellUnique hu (tab i ((nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))))
    have vb:=cellUnique hv (tab (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ilt)))
    have iz:=dyckSemiZeroEq app len (dyckOutsideIter p i) (ub.symm.trans hz)
    change v=(dyckOutsideIter p (i+1)).semilength at vb
    rw [dyckOutsideIterSucc,iz,dyckOutsideZeroValue app len] at vb
    exact vb
  have step1:∀ i u v,NLt i n→Cell a b i u→Cell a b (i+1) v→(u=0→False)→NLt v u := by
    intro i u v hi hu hv hz
    have ilt:i<n := (nLtIff _ _).mp hi
    have ub:=cellUnique hu (tab i ((nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))))
    have vb:=cellUnique hv (tab (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ilt)))
    have inz:dyckOutsideIter p i≠cleanDyckZero := fun e=>hz (ub.trans (congrArg DyckWord.semilength e))
    have l: (cleanDyckOutside (dyckOutsideIter p i)).semilength<(dyckOutsideIter p i).semilength := (dyckPartBoundValues app head last off bounds _ inz).2
    change v=(dyckOutsideIter p (i+1)).semilength at vb
    rw [dyckOutsideIterSucc] at vb
    exact (nLtIff _ _).mpr (Eq.mpr (congrArg (Nat.lt v) ub) (Eq.mpr (congrArg (fun x=>x<(dyckOutsideIter p i).semilength) vb) l))
  exact bad (term a b n n (fn n) first final ((nLeIff _ _).mpr (Nat.le_refl _)) step0 step1)

theorem dyckLeAddIter (app:AppendLaw) (len:DyckLengthLaw) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (p q:DyckWord) (n:Nat) :
    cleanDyckLe (cleanDyckAdd (dyckOutsideIter p n) q) (cleanDyckAdd p q) := by
  induction n generalizing p with
  | zero=>exact Relation.ReflTransGen.refl
  | succ n ih=>
    change cleanDyckLe (cleanDyckAdd (dyckOutsideIter (cleanDyckOutside p) n) q) (cleanDyckAdd p q)
    have ihp:=ih (cleanDyckOutside p)
    by_cases h:p=cleanDyckZero
    · have e:cleanDyckOutside p=p := by cases h; exact dyckOutsideZeroValue app len
      exact Eq.mp (congrArg (cleanDyckLe (cleanDyckAdd (dyckOutsideIter (cleanDyckOutside p) n) q)) (congrArg (fun x=>cleanDyckAdd x q) e)) ihp
    · exact Relation.ReflTransGen.tail ihp (Or.inr (dyckOutsideAddValue app ll hh bb uniq p q h).symm)

theorem dyckLeAddValue (app:AppendLaw) (len:DyckLengthLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (term:DyckOutsideTerminates) (p q:DyckWord) :
    cleanDyckLe q (cleanDyckAdd p q) := by
  have e:=dyckOutsideTerminal app len head last off bounds term p
  have h:=dyckLeAddIter app len ll hh bb uniq p q p.semilength
  rw [e] at h
  exact h

theorem dyckZeroLeValue (app:AppendLaw) (len:DyckLengthLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (term:DyckOutsideTerminates) (p:DyckWord) :
    cleanDyckLe cleanDyckZero p := by
  have e:cleanDyckAdd p cleanDyckZero=p := dyckListExt _ _ (dyckAppendNil p.toList)
  exact Eq.mp (congrArg (cleanDyckLe cleanDyckZero) e) (dyckLeAddValue app len head last off bounds ll hh bb uniq term p cleanDyckZero)

theorem dyckPosValue (app:AppendLaw) (len:DyckLengthLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (path:DyckPathDesc) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (term:DyckOutsideTerminates) (p:DyckWord) :
    cleanDyckLt cleanDyckZero p ↔ p≠cleanDyckZero := by
  constructor
  · intro h e; cases e; exact h.2 Relation.ReflTransGen.refl
  · intro h; constructor
    · exact dyckZeroLeValue app len head last off bounds ll hh bb uniq term p
    · intro le
      have he:=dyckMonotoneValue app len head last off bounds path p cleanDyckZero le
      exact h (dyckSemiZeroEq app len p (Nat.le_antisymm he (Nat.zero_le _)))
abbrev DyckOutsideAddLaw := ∀ p q:DyckWord,p≠cleanDyckZero→cleanDyckOutside (cleanDyckAdd p q)=cleanDyckAdd (cleanDyckOutside p) q

theorem dyckLeAddIterFrom (zero:cleanDyckOutside cleanDyckZero=cleanDyckZero) (outAdd:DyckOutsideAddLaw) (p q:DyckWord) (n:Nat) :
    cleanDyckLe (cleanDyckAdd (dyckOutsideIter p n) q) (cleanDyckAdd p q) := by
  induction n generalizing p with
  | zero=>exact Relation.ReflTransGen.refl
  | succ n ih=>
    change cleanDyckLe (cleanDyckAdd (dyckOutsideIter (cleanDyckOutside p) n) q) (cleanDyckAdd p q)
    have ihp:=ih (cleanDyckOutside p)
    by_cases h:p=cleanDyckZero
    · have e:cleanDyckOutside p=p := by cases h; exact zero
      exact Eq.mp (congrArg (cleanDyckLe (cleanDyckAdd (dyckOutsideIter (cleanDyckOutside p) n) q)) (congrArg (fun x=>cleanDyckAdd x q) e)) ihp
    · exact Relation.ReflTransGen.tail ihp (Or.inr (outAdd p q h).symm)

theorem dyckLeAddFrom (terminal:∀ p:DyckWord,dyckOutsideIter p p.semilength=cleanDyckZero) (zero:cleanDyckOutside cleanDyckZero=cleanDyckZero) (outAdd:DyckOutsideAddLaw) (p q:DyckWord) : cleanDyckLe q (cleanDyckAdd p q) := by
  have h:=dyckLeAddIterFrom zero outAdd p q p.semilength
  rw [terminal p] at h
  exact h

theorem dyckZeroLeFrom (add:∀ p q:DyckWord,cleanDyckLe q (cleanDyckAdd p q)) (p:DyckWord) : cleanDyckLe cleanDyckZero p := by
  have e:cleanDyckAdd p cleanDyckZero=p := dyckListExt _ _ (dyckAppendNil p.toList)
  exact Eq.mp (congrArg (cleanDyckLe cleanDyckZero) e) (add p cleanDyckZero)

theorem dyckAppendAssoc (a b c:List DyckStep) : (a++b)++c=a++(b++c) := by
  induction a with
  | nil=>rfl
  | cons x l ih=>exact congrArg (List.cons x) ih

theorem dyckInfixTrans {a b c:List DyckStep} (ab:List.IsInfix a b) (bc:List.IsInfix b c) : List.IsInfix a c := by
  obtain ⟨s,t,h⟩:=ab
  obtain ⟨u,v,g⟩:=bc
  refine ⟨u++s,t++v,?_⟩
  calc
    (u++s)++a++(t++v)=(u++(s++a))++(t++v) := congrArg (fun l=>l++(t++v)) (dyckAppendAssoc u s a)
    _=u++((s++a)++(t++v)) := dyckAppendAssoc u (s++a) (t++v)
    _=u++(((s++a)++t)++v) := congrArg (fun l=>u++l) (dyckAppendAssoc (s++a) t v).symm
    _=u++(s++a++t)++v := (dyckAppendAssoc u (s++a++t) v).symm
    _=c := by rw [h,g]

abbrev DyckDecompLaw := ∀ p:DyckWord,p≠cleanDyckZero→cleanDyckAdd (cleanDyckNest (cleanDyckInside p)) (cleanDyckOutside p)=p

theorem dyckInfixEdge (decomp:DyckDecompLaw) (iz:cleanDyckInside cleanDyckZero=cleanDyckZero) (oz:cleanDyckOutside cleanDyckZero=cleanDyckZero) (p q:DyckWord) (edge:DyckOrderEdge p q) : List.IsInfix p.toList q.toList := by
  by_cases h:q=cleanDyckZero
  · have eq:p=q := by
      cases h
      cases edge with | inl e=>exact e.trans iz | inr e=>exact e.trans oz
    cases eq
    exact ⟨[],[],dyckAppendNil p.toList⟩
  · have de:=congrArg DyckWord.toList (decomp q h)
    change (U::((cleanDyckInside q).toList++[D]))++(cleanDyckOutside q).toList=q.toList at de
    cases edge with
    | inl e=>
      cases e
      refine ⟨[U],[D]++(cleanDyckOutside q).toList,?_⟩
      exact (by change U::((cleanDyckInside q).toList++([D]++(cleanDyckOutside q).toList))=q.toList; rw [←dyckAppendAssoc]; exact de)
    | inr e=>
      cases e
      refine ⟨U::((cleanDyckInside q).toList++[D]),[],?_⟩
      exact (dyckAppendNil _).trans de

theorem dyckInfixFrom (decomp:DyckDecompLaw) (iz:cleanDyckInside cleanDyckZero=cleanDyckZero) (oz:cleanDyckOutside cleanDyckZero=cleanDyckZero) (p q:DyckWord) (h:cleanDyckLe p q) : List.IsInfix p.toList q.toList := by
  induction h with
  | refl=>exact ⟨[],[],dyckAppendNil p.toList⟩
  | @tail m r prev edge ih=>exact dyckInfixTrans ih (dyckInfixEdge decomp iz oz m r edge)

theorem dyckSuffixFrom (add:∀ p q:DyckWord,cleanDyckLe q (cleanDyckAdd p q)) (countAppend:∀ (s:DyckStep) (l r:List DyckStep),(l++r).count s=l.count s+r.count s) (p q:DyckWord) (h:List.IsSuffix p.toList q.toList) : cleanDyckLe p q := by
  obtain ⟨l,e⟩:=h
  have hc:(q.toList.take l.length).count U=(q.toList.take l.length).count D := by
    have bal:=q.count_U_eq_count_D
    rw [←e,countAppend,countAppend,p.count_U_eq_count_D] at bal
    have b2:l.count U=l.count D := dyckLeftAddCancel _ _ _ ((Nat.add_comm _ _).trans (bal.trans (Nat.add_comm _ _)))
    rw [←e,dyckTakeAppendBound _ _ _ (Nat.le_refl _),dyckTakeFull]
    exact b2
  let r:=cleanDyckTake q l.length hc
  have eq:cleanDyckAdd r p=q := by
    apply dyckListExt
    change q.toList.take l.length++p.toList=q.toList
    rw [←e,dyckTakeAppendBound _ _ _ (Nat.le_refl _),dyckTakeFull]
  exact Eq.mp (congrArg (cleanDyckLe p) eq) (add r p)
end Peanlib.ScopeListSum
