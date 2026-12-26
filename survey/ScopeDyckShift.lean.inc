namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckNestedCore (p:DyckWord) : cleanDyckNested (cleanDyckNest p) := by
  constructor
  · intro h; have e:=congrArg DyckWord.toList h; cases e
  · intro i hi hL
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ i =>
      have hl:(cleanDyckNest p).toList.length=(p.toList.length+1)+1 := congrArg Nat.succ (dyckLengthAppend p.toList [D])
      have ik:i≤p.toList.length := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (Nat.lt (i+1)) hl) hL))
      change ((cleanDyckNest p).toList.take (i+1)).count D < ((cleanDyckNest p).toList.take (i+1)).count U
      rw [dyckNestedCount p i ik D,dyckNestedCount p i ik U]
      exact Nat.lt_succ_of_le (p.count_D_le_count_U i)

abbrev dyckDenestNest (p:DyckWord) := cleanDyckDenest (cleanDyckNest p) (dyckNestedCore p)

theorem dyckDropLastLen (l:List DyckStep) : l.dropLast.length=l.length-1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact congrArg Nat.succ ih

theorem dyckTailLen (l:List DyckStep) : l.tail.length=l.length-1 := by cases l <;> rfl

theorem dyckDenestNestLength (p:DyckWord) : (dyckDenestNest p).toList.length=p.toList.length := by
  change (U::(p.toList++[D])).dropLast.tail.length=p.toList.length
  rw [dyckTailLen,dyckDropLastLen]
  change ((p.toList++[D]).length+1)-1-1=p.toList.length
  rw [dyckLengthAppend]
  rfl

theorem dyckReadAppendLeft (l r:List DyckStep) (i:Nat) (h:i<l.length) : dyckRead (l++r) i=dyckRead l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem dyckReadDropLast (l:List DyckStep) (i:Nat) (h:i<l.dropLast.length) : dyckRead l.dropLast i=dyckRead l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ h)
    | cons b l=>
      cases i with
      | zero=>rfl
      | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem dyckReadTail (l:List DyckStep) (i:Nat) : dyckRead l.tail i=dyckRead l (i+1) := by cases l <;> rfl

theorem dyckBitExt (l r:List DyckStep) (hlen:l.length=r.length) (h:∀ i,i<l.length→dyckBit l i=dyckBit r i) : l=r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons a r=>cases hlen
  | cons a l ih=>
    cases r with
    | nil=>cases hlen
    | cons b r=>
      have e0:=h 0 (Nat.zero_lt_succ _)
      have eq:a=b := by cases a <;> cases b <;> first | rfl | exact False.elim (Nat.noConfusion e0)
      subst b
      exact congrArg (List.cons a) (ih r (Nat.succ.inj hlen) (fun i hi=>h (i+1) (Nat.succ_lt_succ hi)))

abbrev DyckShiftLaw := ∀ a b c d e f L i u v,
  (∀ j x,NLt j L→Cell a b j x→Cell c d (j+1) x) →
  (∀ j x,NLt j L→Cell e f j x→Cell c d (j+1) x) → NLt i L→Cell a b i u→Cell e f i v→u=v

theorem dyckDenestNestValue (app:AppendLaw) (law:DyckShiftLaw) (p:DyckWord) : dyckDenestNest p=p := by
  apply dyckListExt
  let mid:=p.toList
  let nested:=(cleanDyckNest p).toList
  let denested:=(dyckDenestNest p).toList
  have len:=dyckDenestNestLength p
  apply dyckBitExt denested mid len
  intro i hi
  apply Decidable.byContradiction; intro bad
  let L:=mid.length
  have hl:nested.length=L+1+1 := congrArg Nat.succ (dyckLengthAppend mid [D])
  apply tableExists app (dyckBit mid) L
  intro a na; apply na; intro b atab
  apply tableExists app (dyckBit nested) nested.length
  intro c nc; apply nc; intro d ct
  apply tableExists app (dyckBit denested) L
  intro e ne; apply ne; intro f et
  have sh1:∀ j x,NLt j L→Cell a b j x→Cell c d (j+1) x := by
    intro j x hj hx
    have jlt: j<mid.length := (nLtIff _ _).mp hj
    have jnest : j+1<nested.length := Eq.mpr (congrArg (Nat.lt (j+1)) hl) (Nat.lt_trans (Nat.succ_lt_succ jlt) (Nat.lt_succ_self _))
    have fit:=cellUnique hx (atab j hj)
    have sh:dyckBit nested (j+1)=dyckBit mid j := congrArg (dyckFlag U) (dyckReadAppendLeft mid [D] j jlt)
    exact fit.symm ▸ sh ▸ ct (j+1) ((nLtIff _ _).mpr jnest)
  have sh2:∀ j x,NLt j L→Cell e f j x→Cell c d (j+1) x := by
    intro j x hj hx
    have jlt:j<L := (nLtIff _ _).mp hj
    have jnest : j+1<nested.length := Eq.mpr (congrArg (Nat.lt (j+1)) hl) (Nat.lt_trans (Nat.succ_lt_succ jlt) (Nat.lt_succ_self _))
    have jdl:j+1<nested.dropLast.length := by
      rw [dyckDropLastLen,hl]
      exact Nat.succ_lt_succ jlt
    have fit:=cellUnique hx (et j hj)
    have sh:dyckBit denested j=dyckBit nested (j+1) := congrArg (dyckFlag U) ((dyckReadTail nested.dropLast j).trans (dyckReadDropLast nested (j+1) jdl))
    exact fit.symm ▸ sh.symm ▸ ct (j+1) ((nLtIff _ _).mpr jnest)
  have live:NLt i L := (nLtIff _ _).mpr (Eq.mp (congrArg (Nat.lt i) len) hi)
  exact bad (law a b c d e f L i _ _ sh1 sh2 live (atab i live) (et i live)).symm
end Peanlib.ScopeListSum
