namespace Peanlib.ScopeListSum
open DyckStep BinaryTree

theorem dyckPartDecompCore (p:DyckWord) (h:p≠cleanDyckZero) : cleanDyckAdd (cleanDyckNest (cleanDyckInside p)) (cleanDyckOutside p)=p := by
  unfold cleanDyckInside cleanDyckOutside
  rw [dif_neg h,dif_neg h]
  apply dyckListExt
  change (U::(((p.toList.take (p.firstReturn+1)).dropLast.tail)++[D]))++p.toList.drop (p.firstReturn+1)=p.toList
  have e:=dyckDecomposeCore (cleanDyckTake p (p.firstReturn+1) (dyckFirstHitCore p h)) (dyckFirstTakeNested p h).1
  change U::(((p.toList.take (p.firstReturn+1)).dropLast.tail)++[D])=p.toList.take (p.firstReturn+1) at e
  rw [e,dyckTakeDrop]

theorem dyckPartSemiCore (p:DyckWord) (h:p≠cleanDyckZero) : (cleanDyckInside p).semilength+(cleanDyckOutside p).semilength+1=p.semilength := by
  have e:=congrArg DyckWord.semilength (dyckPartDecompCore p h)
  change ((U::((cleanDyckInside p).toList++[D]))++(cleanDyckOutside p).toList).count U=p.semilength at e
  rw [dyckCountAppend,dyckCountCons,dyckCountAppend] at e
  change ((cleanDyckInside p).semilength+0+1)+(cleanDyckOutside p).semilength=p.semilength at e
  exact ((Nat.add_assoc _ _ _).trans ((congrArg ((cleanDyckInside p).semilength+·) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _).symm)).trans e

theorem dyckPartInsideLtCore (p:DyckWord) (h:p≠cleanDyckZero) : (cleanDyckInside p).semilength<p.semilength := by
  rw [←dyckPartSemiCore p h]
  exact Nat.succ_le_succ (Nat.le_add_right _ _)

theorem dyckPartOutsideLtCore (p:DyckWord) (h:p≠cleanDyckZero) : (cleanDyckOutside p).semilength<p.semilength := by
  rw [←dyckPartSemiCore p h]
  exact Nat.succ_le_succ (Nat.le_add_left _ _)

def cleanDyckToTree (p:DyckWord) : BinaryTree Unit :=
  if p=cleanDyckZero then BinaryTree.nil else BinaryTree.node () (cleanDyckToTree (cleanDyckInside p)) (cleanDyckToTree (cleanDyckOutside p))
termination_by p.semilength
decreasing_by exacts [dyckPartInsideLtCore _ ‹_›,dyckPartOutsideLtCore _ ‹_›]

def cleanDyckOfTree : BinaryTree Unit→DyckWord
  | .nil=>cleanDyckZero
  | .node _ l r=>cleanDyckAdd (cleanDyckNest (cleanDyckOfTree l)) (cleanDyckOfTree r)
def dyckTreeF (p:DyckWord) (rec:∀ y:DyckWord,y.semilength<p.semilength→BinaryTree Unit) : BinaryTree Unit :=
  if h:p=cleanDyckZero then BinaryTree.nil else BinaryTree.node () (rec (cleanDyckInside p) (dyckPartInsideLtCore p h)) (rec (cleanDyckOutside p) (dyckPartOutsideLtCore p h))

abbrev dyckTreeGo (fuel:Nat) (p:DyckWord) (h:p.semilength<fuel) : BinaryTree Unit := WellFounded.Nat.fix.go DyckWord.semilength dyckTreeF fuel p h

theorem dyckNodeCongr (a b c d:BinaryTree Unit) (h:a=b) (i:c=d) : BinaryTree.node () a c=BinaryTree.node () b d := by cases h; cases i; rfl

theorem dyckTreeGoCongr (n m:Nat) (p:DyckWord) (hn:p.semilength<n) (hm:p.semilength<m) : dyckTreeGo n p hn=dyckTreeGo m p hm := by
  induction n generalizing m p with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih=>
    cases m with
    | zero=>exact False.elim (Nat.not_lt_zero _ hm)
    | succ m=>
      change dyckTreeF p (fun y h=>dyckTreeGo n y (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hn)))=dyckTreeF p (fun y h=>dyckTreeGo m y (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hm)))
      unfold dyckTreeF
      by_cases h:p=cleanDyckZero
      · rw [dif_pos h,dif_pos h]
      · rw [dif_neg h,dif_neg h]
        exact dyckNodeCongr _ _ _ _ (ih m (cleanDyckInside p) _ _) (ih m (cleanDyckOutside p) _ _)

theorem dyckTreeGoNative (n:Nat) (p:DyckWord) (hn:p.semilength<n) : dyckTreeGo n p hn=cleanDyckToTree p := by
  delta cleanDyckToTree
  change dyckTreeGo n p hn=WellFounded.Nat.fix DyckWord.semilength dyckTreeF p
  delta WellFounded.Nat.fix
  apply dyckTreeGoCongr

theorem dyckTreeUnfold (p:DyckWord) : cleanDyckToTree p=if p=cleanDyckZero then BinaryTree.nil else BinaryTree.node () (cleanDyckToTree (cleanDyckInside p)) (cleanDyckToTree (cleanDyckOutside p)) := by
  rw [←dyckTreeGoNative (p.semilength+1) p (Nat.lt_succ_self _)]
  change dyckTreeF p (fun y h=>dyckTreeGo p.semilength y h)=_
  unfold dyckTreeF
  by_cases h:p=cleanDyckZero
  · rw [dif_pos h,if_pos h]
  · rw [dif_neg h,if_neg h]
    exact dyckNodeCongr _ _ _ _ (dyckTreeGoNative _ _ _) (dyckTreeGoNative _ _ _)
theorem dyckOfToFuel (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (n:Nat) (p:DyckWord) (hp:p.semilength≤n) : cleanDyckOfTree (cleanDyckToTree p)=p := by
  induction n generalizing p with
  | zero=>
    by_cases h:p=cleanDyckZero
    · cases h; rw [dyckTreeUnfold,if_pos rfl]; rfl
    · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (dyckPartBoundValues app head last off bounds p h).1 hp))
  | succ n ih=>
    by_cases h:p=cleanDyckZero
    · cases h; rw [dyckTreeUnfold,if_pos rfl]; rfl
    · rw [dyckTreeUnfold,if_neg h]
      change cleanDyckAdd (cleanDyckNest (cleanDyckOfTree (cleanDyckToTree (cleanDyckInside p)))) (cleanDyckOfTree (cleanDyckToTree (cleanDyckOutside p)))=p
      have bd:=dyckPartBoundValues app head last off bounds p h
      rw [ih (cleanDyckInside p) (Nat.le_of_succ_le_succ (Nat.le_trans bd.1 hp)),ih (cleanDyckOutside p) (Nat.le_of_succ_le_succ (Nat.le_trans bd.2 hp))]
      exact dyckPartDecompositionValue app head last p h

theorem dyckOfToValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (p:DyckWord) : cleanDyckOfTree (cleanDyckToTree p)=p :=
  dyckOfToFuel app head last off bounds p.semilength p (Nat.le_refl _)

theorem dyckToOfValue (app:AppendLaw) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (shift:DyckShiftLaw) (t:BinaryTree Unit) : cleanDyckToTree (cleanDyckOfTree t)=t := by
  induction t with
  | nil=>change cleanDyckToTree cleanDyckZero=BinaryTree.nil; rw [dyckTreeUnfold,if_pos rfl]
  | node v l r il ir=>
    cases v
    let a:=cleanDyckOfTree l
    let b:=cleanDyckOfTree r
    have nz:cleanDyckNest a≠cleanDyckZero := (dyckNestedCore a).1
    have nz2:cleanDyckAdd (cleanDyckNest a) b≠cleanDyckZero := dyckAddNeZero _ _ nz
    change cleanDyckToTree (cleanDyckAdd (cleanDyckNest a) b)=BinaryTree.node () l r
    rw [dyckTreeUnfold,if_neg nz2,dyckInsideAddValue app ll hh bb uniq _ _ nz,dyckInsideNestValue app uniq shift a,
       dyckOutsideAddValue app ll hh bb uniq _ _ nz,dyckOutsideNestValue app uniq a]
    exact dyckNodeCongr _ _ _ _ il ir

def dyckTreeDecEq : (a b:BinaryTree Unit)→Decidable (a=b)
  | .nil,.nil=>isTrue rfl
  | .nil,.node _ _ _=>isFalse (fun h=>nomatch h)
  | .node _ _ _,.nil=>isFalse (fun h=>nomatch h)
  | .node () l r,.node () l2 r2=>
    match dyckTreeDecEq l l2,dyckTreeDecEq r r2 with
    | isTrue hl,isTrue hr=>isTrue (dyckNodeCongr _ _ _ _ hl hr)
    | isFalse hl,_=>isFalse (fun h=>hl (by cases h; rfl))
    | _,isFalse hr=>isFalse (fun h=>hr (by cases h; rfl))
end Peanlib.ScopeListSum
