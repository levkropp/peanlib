namespace Peanlib.ScopeListSum
open DyckStep
abbrev cleanDyckLe (p q:DyckWord) : Prop := Relation.ReflTransGen (fun p q:DyckWord=>p=cleanDyckInside q ∨ p=cleanDyckOutside q) p q
abbrev cleanDyckLt (p q:DyckWord) : Prop := cleanDyckLe p q ∧ ¬cleanDyckLe q p
abbrev DyckOrderEdge (p q:DyckWord) : Prop := p=cleanDyckInside q ∨ p=cleanDyckOutside q

theorem dyckOrderEdgeZero (app:AppendLaw) (len:DyckLengthLaw) (p q:DyckWord) (h:q=cleanDyckZero) (edge:DyckOrderEdge p q) : p=q := by
  cases h
  cases edge with
  | inl h=>exact h.trans (dyckInsideZeroValue app len)
  | inr h=>exact h.trans (dyckOutsideZeroValue app len)

theorem dyckOrderEdgeLt (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (p q:DyckWord) (h:q≠cleanDyckZero) (edge:DyckOrderEdge p q) : p.semilength<q.semilength := by
  cases edge with
  | inl e=>exact Eq.mpr (congrArg (fun z=>z.semilength<q.semilength) e) (dyckPartBoundValues app head last off bounds q h).1
  | inr e=>exact Eq.mpr (congrArg (fun z=>z.semilength<q.semilength) e) (dyckPartBoundValues app head last off bounds q h).2

theorem dyckOrderEdgeLe (app:AppendLaw) (len:DyckLengthLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (p q:DyckWord) (edge:DyckOrderEdge p q) : p.semilength≤q.semilength := by
  by_cases h:q=cleanDyckZero
  · exact Nat.le_of_eq (congrArg DyckWord.semilength (dyckOrderEdgeZero app len p q h edge))
  · exact Nat.le_of_lt (dyckOrderEdgeLt app head last off bounds p q h edge)

inductive DyckDescending : List Nat→Prop where
  | one (a:Nat) : DyckDescending [a]
  | cons {a b:Nat} {l:List Nat} : b≤a → DyckDescending (b::l) → DyckDescending (a::b::l)

theorem dyckDescRead (l:List Nat) (h:DyckDescending l) (i:Nat) (hi:i+1<l.length) : readNat l (i+1)≤readNat l i := by
  induction h generalizing i with
  | one a => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
  | @cons a b l hb hd ih =>
    cases i with
    | zero=>exact hb
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem dyckOrderPath (app:AppendLaw) (len:DyckLengthLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (p q:DyckWord) (h:cleanDyckLe p q) :
    ∃ l:List Nat,DyckDescending (q.semilength::l) ∧ readNat (q.semilength::l) l.length=p.semilength := by
  induction h with
  | refl => exact ⟨[],DyckDescending.one _,rfl⟩
  | @tail m r hmr edge ih =>
    obtain ⟨l,desc,he⟩:=ih
    exact ⟨m.semilength::l,DyckDescending.cons (dyckOrderEdgeLe app len head last off bounds m r edge) desc,he⟩

abbrev DyckPathDesc := ∀ a b n,∀ x y,Cell a b 0 x→Cell a b n y→(∀ i u v,NLt i n→Cell a b i u→Cell a b (i+1) v→NLe v u)→NLe y x

theorem dyckMonotoneValue (app:AppendLaw) (len:DyckLengthLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (path:DyckPathDesc) (p q:DyckWord) (h:cleanDyckLe p q) : p.semilength≤q.semilength := by
  obtain ⟨l,desc,he⟩:=dyckOrderPath app len head last off bounds p q h
  let z:=q.semilength::l
  apply Decidable.byContradiction; intro bad
  apply tableExists app (readNat z) (l.length+1)
  intro a na; apply na; intro b tab
  have start:Cell a b 0 q.semilength := tab 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have endp:Cell a b l.length p.semilength := Eq.mp (congrArg (Cell a b l.length) he) (tab l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _)))
  have step:∀ i u v, NLt i l.length→Cell a b i u→Cell a b (i+1) v→NLe v u := by
    intro i u v hi hu hv
    have ilt := (nLtIff _ _).mp hi
    have vb:=cellUnique hv (tab (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ilt)))
    have ub:=cellUnique hu (tab i ((nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))))
    have le:=dyckDescRead z desc i (Nat.succ_lt_succ ilt)
    exact (nLeIff _ _).mpr (Eq.mpr (congrArg (Nat.le v) ub) (Eq.mpr (congrArg (fun t=>t≤readNat z i) vb) le))
  exact bad ((nLeIff _ _).mp (path a b l.length _ _ start endp step))

theorem dyckOrderEqValue (app:AppendLaw) (len:DyckLengthLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (path:DyckPathDesc) (p q:DyckWord) (h:cleanDyckLe p q) : p.semilength=q.semilength→p=q := by
  induction h with
  | refl=>intro _; rfl
  | @tail m r prev edge ih=>
    intro eq
    by_cases hz:r=cleanDyckZero
    · have em:=dyckOrderEdgeZero app len m r hz edge
      exact (ih (eq.trans (congrArg DyckWord.semilength em).symm)).trans em
    · have lt:=dyckOrderEdgeLt app head last off bounds m r hz edge
      have le:=dyckMonotoneValue app len head last off bounds path p m prev
      exact False.elim (Nat.not_lt_of_ge (eq ▸ le) lt)

theorem dyckStrictMonoValue (app:AppendLaw) (len:DyckLengthLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (path:DyckPathDesc) (p q:DyckWord) (h:cleanDyckLt p q) : p.semilength<q.semilength := by
  apply Nat.lt_of_le_of_ne (dyckMonotoneValue app len head last off bounds path p q h.1)
  intro eq
  have ep:=dyckOrderEqValue app len head last off bounds path p q h.1 eq
  cases ep
  exact h.2 Relation.ReflTransGen.refl
end Peanlib.ScopeListSum
