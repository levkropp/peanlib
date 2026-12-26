namespace Peanlib.ScopeListSum
universe u v
theorem sortPairChainPA {α:Type u} (r:α→α→Prop) (trans:∀ a b c,r a b→r b c→r a c) (l:List α) :
    List.Pairwise r l↔List.IsChain r l := by
  constructor
  · intro h
    induction h with
    | nil=>exact List.IsChain.nil
    | @cons a l hhead htail ih=>
      cases l with
      | nil=>exact List.IsChain.singleton a
      | cons b l=>exact List.IsChain.cons_cons (hhead b (List.Mem.head _)) ih
  · intro h
    induction h with
    | nil=>exact List.Pairwise.nil
    | singleton a=>exact List.Pairwise.cons (fun b hb=>False.elim (nomatch hb)) List.Pairwise.nil
    | @cons_cons a b l hab hchain ih=>
      apply List.Pairwise.cons _ ih
      intro c hc
      cases hc with
      | head=>exact hab
      | tail _ hc=>
        cases ih with
        | cons hhead htail=>exact trans a b c hab (hhead c hc)
theorem sortReverseGetCF {α:Type u} (l:List α) (i j:Nat) (hi:i<l.reverse.length) (hj:j<l.length) (e:i+j+1=l.length) :
    l.reverse.get ⟨i,hi⟩=l.get ⟨j,hj⟩ :=
  Option.some.inj ((rotGetSome l.reverse i hi).symm.trans ((rotRevGet l i j e).trans (rotGetSome l j hj)))
theorem sortReversePairTo {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (rev:SortReverseOrder)
    (r:α→α→Prop) (l:List α) (h:List.Pairwise r l.reverse) : List.Pairwise (fun a b=>r b a) l := by
  apply (sortPairIndexPA shift unshift zero _ l).mpr
  intro i j hij
  let x:=l.length-(j.val+1)
  let y:=l.length-(i.val+1)
  have ex:j.val+x+1=l.length:=rotCompWitness j.val l.length j.isLt
  have ey:i.val+y+1=l.length:=rotCompWitness i.val l.length i.isLt
  have hx:x<l.reverse.length:=(rotRevLen l).symm ▸ (nLtIff _ _).mp (comp l.length j.val x ex)
  have hy:y<l.reverse.length:=(rotRevLen l).symm ▸ (nLtIff _ _).mp (comp l.length i.val y ey)
  have hxy:x<y:=(nLtIff _ _).mp (rev l.length i.val j.val y x ey ex ((nLtIff _ _).mpr hij))
  have hrel:=(sortPairIndexPA shift unshift zero r l.reverse).mp h ⟨x,hx⟩ ⟨y,hy⟩ hxy
  have e1:=sortReverseGetCF l x j.val hx j.isLt ((congrArg Nat.succ (Nat.add_comm x j.val)).trans ex)
  have e2:=sortReverseGetCF l y i.val hy i.isLt ((congrArg Nat.succ (Nat.add_comm y i.val)).trans ey)
  exact e1 ▸ e2 ▸ hrel
theorem sortReversePairPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (rev:SortReverseOrder)
    (r:α→α→Prop) (l:List α) : List.Pairwise r l.reverse↔List.Pairwise (fun a b=>r b a) l := by
  constructor
  · exact sortReversePairTo shift unshift zero comp rev r l
  · intro h
    have h':List.Pairwise (fun a b=>r b a) l.reverse.reverse:=(rotRevInv l).symm ▸ h
    exact sortReversePairTo shift unshift zero comp rev (fun a b=>r b a) l.reverse h'
theorem sortMapGetCF {α:Type u} {β:Type v} (f:α→β) (l:List α) (i:Nat) (hi:i<l.length) (hi':i<(l.map f).length) :
    (l.map f).get ⟨i,hi'⟩=f (l.get ⟨i,hi⟩) := by
  apply Option.some.inj
  rw [←rotGetSome (l.map f) i hi',rotMapGet,rotGetSome l i hi]
  rfl
theorem sortPairMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (r:α→α→Prop) (s:β→β→Prop) (f:α→β) (l:List α) (h:∀ a b,s (f a) (f b)↔r a b) :
    List.Pairwise s (l.map f)↔List.Pairwise r l := by
  constructor
  · intro hp
    apply (sortPairIndexPA shift unshift zero r l).mpr
    intro i j hij
    have hi:i.val<(l.map f).length:=(rotMapLen f l).symm ▸ i.isLt
    have hj:j.val<(l.map f).length:=(rotMapLen f l).symm ▸ j.isLt
    have hp':=(sortPairIndexPA shift unshift zero s (l.map f)).mp hp ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    have ei:=sortMapGetCF f l i.val i.isLt hi
    have ej:=sortMapGetCF f l j.val j.isLt hj
    exact (h (l.get i) (l.get j)).mp (ei ▸ ej ▸ hp')
  · intro hp
    apply (sortPairIndexPA shift unshift zero s (l.map f)).mpr
    intro i j hij
    have hi:i.val<l.length:=(rotMapLen f l) ▸ i.isLt
    have hj:j.val<l.length:=(rotMapLen f l) ▸ j.isLt
    have hp':=(sortPairIndexPA shift unshift zero r l).mp hp ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    have ei:=sortMapGetCF f l i.val hi i.isLt
    have ej:=sortMapGetCF f l j.val hj j.isLt
    exact ei.symm ▸ ej.symm ▸ (h (l.get ⟨i.val,hi⟩) (l.get ⟨j.val,hj⟩)).mpr hp'
end Peanlib.ScopeListSum
