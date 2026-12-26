namespace Peanlib.ScopeListSum
open DyckStep BinaryTree
abbrev DyckTreeRow := Nat×Nat

def dyckRowRead : List DyckTreeRow→Nat→DyckTreeRow
  | [],_ => (0,0)
  | a::_,0=>a
  | _::l,i+1=>dyckRowRead l i

theorem dyckRowLengthApp (l r:List DyckTreeRow) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem dyckRowReadLeft (l r:List DyckTreeRow) (i:Nat) (h:i<l.length) : dyckRowRead (l++r) i=dyckRowRead l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem dyckRowReadShift (l r:List DyckTreeRow) (i:Nat) : dyckRowRead (l++r) (l.length+i)=dyckRowRead r i := by
  induction l with
  | nil=>change dyckRowRead r (0+i)=_; rw [Nat.zero_add]
  | cons a l ih=>change dyckRowRead (a::(l++r)) (l.length+1+i)=_; rw [Nat.succ_add]; exact ih

abbrev dyckRowJoin (a b:DyckTreeRow) : DyckTreeRow := (a.1+b.1+1,a.2+b.2+1)
abbrev DyckRowsValid (l:List DyckTreeRow) := ∀ i:Nat,i<l.length→dyckRowRead l i=(0,0) ∨ ∃ j k:Nat,j<i ∧ k<i ∧ dyckRowRead l i=dyckRowJoin (dyckRowRead l j) (dyckRowRead l k)

theorem dyckRowsValidAppend (l r:List DyckTreeRow) (hl:DyckRowsValid l) (hr:DyckRowsValid r) : DyckRowsValid (l++r) := by
  intro i hi
  by_cases il:i<l.length
  · rw [dyckRowReadLeft l r i il]
    cases hl i il with
    | inl e=>exact Or.inl e
    | inr h=>
      obtain ⟨j,k,hj,hk,e⟩:=h
      refine Or.inr ⟨j,k,hj,hk,?_⟩
      rw [dyckRowReadLeft l r j (Nat.lt_trans hj il),dyckRowReadLeft l r k (Nat.lt_trans hk il)]
      exact e
  · let v:=i-l.length
    have e:l.length+v=i := addSub (Nat.le_of_not_gt il)
    have iv:v<r.length := by
      rw [dyckRowLengthApp,←e] at hi
      exact dyckLeftAddLeCancel l.length (v+1) r.length hi
    rw [←e,dyckRowReadShift]
    cases hr v iv with
    | inl h=>exact Or.inl h
    | inr h=>
      obtain ⟨j,k,hj,hk,eq⟩:=h
      refine Or.inr ⟨l.length+j,l.length+k,Nat.add_lt_add_left hj _,Nat.add_lt_add_left hk _,?_⟩
      rw [dyckRowReadShift,dyckRowReadShift]
      exact eq

theorem dyckRowsValidSnoc (l:List DyckTreeRow) (v:DyckTreeRow) (hl:DyckRowsValid l) (j k:Nat) (hj:j<l.length) (hk:k<l.length) (e:v=dyckRowJoin (dyckRowRead l j) (dyckRowRead l k)) : DyckRowsValid (l++[v]) := by
  intro i hi
  by_cases il:i<l.length
  · rw [dyckRowReadLeft l [v] i il]
    cases hl i il with
    | inl h=>exact Or.inl h
    | inr h=>
      obtain ⟨u,w,hu,hw,he⟩:=h
      refine Or.inr ⟨u,w,hu,hw,?_⟩
      rw [dyckRowReadLeft l [v] u (Nat.lt_trans hu il),dyckRowReadLeft l [v] w (Nat.lt_trans hw il)]
      exact he
  · have he:i=l.length := Nat.le_antisymm (Nat.le_of_lt_succ (Eq.mp (congrArg (Nat.lt i) (dyckRowLengthApp l [v])) hi)) (Nat.le_of_not_gt il)
    rw [he]
    refine Or.inr ⟨j,k,hj,hk,?_⟩
    rw [dyckRowReadLeft l [v] j hj,dyckRowReadLeft l [v] k hk]
    exact (dyckRowReadShift l [v] 0).trans e

abbrev DyckTreeRowsWitness (p:DyckWord) := ∃ l:List DyckTreeRow,∃ n:Nat,l.length=n+1 ∧ DyckRowsValid l ∧ dyckRowRead l n=(p.semilength,(cleanDyckToTree p).numNodes)

theorem dyckRowPairEq (a b c d:Nat) (h:a=b) (g:c=d) : (a,c)=(b,d) := by cases h; cases g; rfl

theorem dyckTreeRowsZero : DyckTreeRowsWitness cleanDyckZero := by
  refine ⟨[(0,0)],0,rfl,?_,?_⟩
  · intro i hi
    cases i with
    | zero=>exact Or.inl rfl
    | succ i=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
  · rw [dyckTreeUnfold,if_pos rfl]; rfl

theorem dyckTreeRowsJoin (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (p:DyckWord) (h:p≠cleanDyckZero) (wl:DyckTreeRowsWitness (cleanDyckInside p)) (wr:DyckTreeRowsWitness (cleanDyckOutside p)) : DyckTreeRowsWitness p := by
  obtain ⟨l,n,ln,lv,le⟩:=wl
  obtain ⟨r,m,rm,rv,re⟩:=wr
  let rows:=l++r
  let endRow:DyckTreeRow:=(p.semilength,(cleanDyckToTree p).numNodes)
  have rl:rows.length=l.length+r.length := dyckRowLengthApp l r
  have nn:n<l.length := Eq.mpr (congrArg (Nat.lt n) ln) (Nat.lt_succ_self _)
  have mm:m<r.length := Eq.mpr (congrArg (Nat.lt m) rm) (Nat.lt_succ_self _)
  have nL:n<rows.length := Eq.mpr (congrArg (Nat.lt n) rl) (Nat.lt_of_lt_of_le nn (Nat.le_add_right _ _))
  have mL:l.length+m<rows.length := Eq.mpr (congrArg (Nat.lt (l.length+m)) rl) (Nat.add_lt_add_left mm _)
  have ej:dyckRowRead rows n=( (cleanDyckInside p).semilength,(cleanDyckToTree (cleanDyckInside p)).numNodes) := (dyckRowReadLeft l r n nn).trans le
  have ek:dyckRowRead rows (l.length+m)=((cleanDyckOutside p).semilength,(cleanDyckToTree (cleanDyckOutside p)).numNodes) := (dyckRowReadShift l r m).trans re
  have er:endRow=dyckRowJoin (dyckRowRead rows n) (dyckRowRead rows (l.length+m)) := by
    rw [ej,ek]
    apply dyckRowPairEq
    · exact (dyckPartSemiValue app head last off p h).symm
    · change (cleanDyckToTree p).numNodes=(cleanDyckToTree (cleanDyckInside p)).numNodes+(cleanDyckToTree (cleanDyckOutside p)).numNodes+1
      rw [dyckTreeUnfold p,if_neg h]; rfl
  refine ⟨rows++[endRow],rows.length,dyckRowLengthApp rows [endRow],dyckRowsValidSnoc rows endRow (dyckRowsValidAppend l r lv rv) n (l.length+m) nL mL er,?_⟩
  exact dyckRowReadShift rows [endRow] 0

theorem dyckTreeRowsFuel (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (n:Nat) (p:DyckWord) (hp:p.semilength≤n) : DyckTreeRowsWitness p := by
  induction n generalizing p with
  | zero=>
    by_cases h:p=cleanDyckZero
    · cases h; exact dyckTreeRowsZero
    · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (dyckPartBoundValues app head last off bounds p h).1 hp))
  | succ n ih=>
    by_cases h:p=cleanDyckZero
    · cases h; exact dyckTreeRowsZero
    · have bd:=dyckPartBoundValues app head last off bounds p h
      exact dyckTreeRowsJoin app head last off p h (ih (cleanDyckInside p) (Nat.le_of_succ_le_succ (Nat.le_trans bd.1 hp))) (ih (cleanDyckOutside p) (Nat.le_of_succ_le_succ (Nat.le_trans bd.2 hp)))

abbrev DyckMeasureBranch (a b c d i u v:Nat) : Prop := NEx fun j=>NEx fun k=>NEx fun x1=>NEx fun x2=>NEx fun y1=>NEx fun y2=>
    NPair (NLt j i) (NPair (NLt k i) (NPair (Cell a b j x1) (NPair (Cell c d j x2) (NPair (Cell a b k y1) (NPair (Cell c d k y2) (NPair (u=x1+y1+1) (v=x2+y2+1)))))))
abbrev DyckMeasureValid (a b c d L:Nat) := ∀ i u v,NLe i L→Cell a b i u→Cell c d i v→(NPair (u=0) (v=0)→False)→DyckMeasureBranch a b c d i u v
abbrev DyckMeasureLaw := ∀ a b c d L u v,DyckMeasureValid a b c d L→Cell a b L u→Cell c d L v→u=v

theorem dyckNPairIntro {P Q:Prop} (p:P) (q:Q) : NPair P Q := fun no=>no p q

theorem dyckNExIntro {P:Nat→Prop} (i:Nat) (h:P i) : NEx P := fun no=>no i h

theorem dyckNumNodesValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (law:DyckMeasureLaw) (p:DyckWord) : (cleanDyckToTree p).numNodes=p.semilength := by
  obtain ⟨l,n,ln,lv,le⟩:=dyckTreeRowsFuel app head last off bounds p.semilength p (Nat.le_refl _)
  let A:=fun i=>(dyckRowRead l i).1
  let B:=fun i=>(dyckRowRead l i).2
  apply Decidable.byContradiction; intro bad
  apply tableExists app A l.length
  intro a na; apply na; intro b atab
  apply tableExists app B l.length
  intro c nc; apply nc; intro d btab
  have nl:NLt n l.length := (nLtIff _ _).mpr (Eq.mpr (congrArg (Nat.lt n) ln) (Nat.lt_succ_self _))
  have xa:Cell a b n p.semilength := Eq.mp (congrArg (Cell a b n) (congrArg Prod.fst le)) (atab n nl)
  have xb:Cell c d n (cleanDyckToTree p).numNodes := Eq.mp (congrArg (Cell c d n) (congrArg Prod.snd le)) (btab n nl)
  have valid:DyckMeasureValid a b c d n := by
    intro i u v hi hu hv notZero
    have il:i<l.length := Eq.mpr (congrArg (Nat.lt i) ln) (Nat.lt_succ_of_le ((nLeIff _ _).mp hi))
    have ilp:NLt i l.length := (nLtIff _ _).mpr il
    have eu:=cellUnique hu (atab i ilp)
    have ev:=cellUnique hv (btab i ilp)
    cases lv i il with
    | inl e=>exact False.elim (notZero (dyckNPairIntro (eu.trans (congrArg Prod.fst e)) (ev.trans (congrArg Prod.snd e))))
    | inr h=>
      obtain ⟨j,k,hj,hk,e⟩:=h
      have jlp:NLt j l.length := (nLtIff _ _).mpr (Nat.lt_trans hj il)
      have klp:NLt k l.length := (nLtIff _ _).mpr (Nat.lt_trans hk il)
      refine dyckNExIntro j ?_
      refine dyckNExIntro k ?_
      refine dyckNExIntro (A j) ?_
      refine dyckNExIntro (B j) ?_
      refine dyckNExIntro (A k) ?_
      refine dyckNExIntro (B k) ?_
      refine dyckNPairIntro ((nLtIff _ _).mpr hj) ?_
      refine dyckNPairIntro ((nLtIff _ _).mpr hk) ?_
      refine dyckNPairIntro (atab j jlp) ?_
      refine dyckNPairIntro (btab j jlp) ?_
      refine dyckNPairIntro (atab k klp) ?_
      refine dyckNPairIntro (btab k klp) ?_
      exact dyckNPairIntro (eu.trans (congrArg Prod.fst e)) (ev.trans (congrArg Prod.snd e))
  exact bad (law a b c d n _ _ valid xa xb).symm
end Peanlib.ScopeListSum
