namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckAddNeZero (p q:DyckWord) (h:p≠cleanDyckZero) : cleanDyckAdd p q≠cleanDyckZero := by
  intro e
  have he:=congrArg DyckWord.toList e
  change p.toList++q.toList=[] at he
  cases hp:p.toList with
  | nil=>exact h (dyckListExt p cleanDyckZero hp)
  | cons a l=> rw [hp] at he; cases he

theorem dyckDropAppendBound (l r:List DyckStep) (i:Nat) (hi:i≤l.length) : (l++r).drop i=l.drop i++r := by
  induction l generalizing i with
  | nil=>cases i with | zero=>cases r <;> rfl | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.le_of_succ_le_succ hi)

theorem dyckDropAll (l:List DyckStep) (i:Nat) (hi:l.length≤i) : l.drop i=[] := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with | zero=>exact False.elim (Nat.not_succ_le_zero _ hi) | succ i=>exact ih i (Nat.le_of_succ_le_succ hi)

theorem dyckInsideAddValue (app:AppendLaw) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (p q:DyckWord) (h:p≠cleanDyckZero) :
    cleanDyckInside (cleanDyckAdd p q)=cleanDyckInside p := by
  have hr:=dyckFirstAddValue app ll hh bb uniq p q
  rw [if_neg h] at hr
  unfold cleanDyckInside
  rw [dif_neg (dyckAddNeZero p q h),dif_neg h]
  apply dyckListExt
  change ((p.toList++q.toList).take ((cleanDyckAdd p q).firstReturn+1)).dropLast.tail=(p.toList.take (p.firstReturn+1)).dropLast.tail
  rw [hr,dyckTakeAppendBound p.toList q.toList _ (dyckReturnLtValue app ll p h)]

theorem dyckOutsideAddValue (app:AppendLaw) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (p q:DyckWord) (h:p≠cleanDyckZero) :
    cleanDyckOutside (cleanDyckAdd p q)=cleanDyckAdd (cleanDyckOutside p) q := by
  have hr:=dyckFirstAddValue app ll hh bb uniq p q
  rw [if_neg h] at hr
  unfold cleanDyckOutside
  rw [dif_neg (dyckAddNeZero p q h),dif_neg h]
  apply dyckListExt
  change (p.toList++q.toList).drop ((cleanDyckAdd p q).firstReturn+1)=p.toList.drop (p.firstReturn+1)++q.toList
  rw [hr,dyckDropAppendBound p.toList q.toList _ (dyckReturnLtValue app ll p h)]

theorem dyckInsideNestValue (app:AppendLaw) (uniq:DyckReturnUniq) (shift:DyckShiftLaw) (p:DyckWord) : cleanDyckInside (cleanDyckNest p)=p := by
  have hr:=dyckFirstNestValue app uniq p
  have hl:(cleanDyckNest p).toList.length=p.toList.length+1+1 := congrArg Nat.succ (dyckLengthAppend p.toList [D])
  unfold cleanDyckInside
  rw [dif_neg (dyckNestedCore p).1]
  apply dyckListExt
  change ((cleanDyckNest p).toList.take ((cleanDyckNest p).firstReturn+1)).dropLast.tail=p.toList
  rw [hr,←hl,dyckTakeFull]
  exact congrArg DyckWord.toList (dyckDenestNestValue app shift p)

theorem dyckOutsideNestValue (app:AppendLaw) (uniq:DyckReturnUniq) (p:DyckWord) : cleanDyckOutside (cleanDyckNest p)=cleanDyckZero := by
  have hr:=dyckFirstNestValue app uniq p
  have hl:(cleanDyckNest p).toList.length=p.toList.length+1+1 := congrArg Nat.succ (dyckLengthAppend p.toList [D])
  unfold cleanDyckOutside
  rw [dif_neg (dyckNestedCore p).1]
  apply dyckListExt
  change (cleanDyckNest p).toList.drop ((cleanDyckNest p).firstReturn+1)=[]
  rw [hr,←hl]
  exact dyckDropAll _ _ (Nat.le_refl _)
end Peanlib.ScopeListSum
