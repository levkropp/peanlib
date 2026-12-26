namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckTakeTakeBound (l:List DyckStep) (i k:Nat) (h:k≤i) : (l.take i).take k=l.take k := by
  induction l generalizing i k with
  | nil=>cases i <;> cases k <;> rfl
  | cons a l ih=>
    cases i with
    | zero=>cases k with | zero=>rfl | succ k=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ i=>
      cases k with
      | zero=>rfl
      | succ k=>exact congrArg (List.cons a) (ih i k (Nat.le_of_succ_le_succ h))

theorem dyckTakeLenExact (l:List DyckStep) (i:Nat) (h:i≤l.length) : (l.take i).length=i := by
  induction l generalizing i with
  | nil=>cases i with | zero=>rfl | succ i=>exact False.elim (Nat.not_succ_le_zero _ h)
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact congrArg Nat.succ (ih i (Nat.le_of_succ_le_succ h))

theorem dyckTakeDrop (l:List DyckStep) (i:Nat) : l.take i++l.drop i=l := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact congrArg (List.cons a) (ih i)

theorem dyckTakeDropPrefix (l:List DyckStep) (i k:Nat) : l.take i++(l.drop i).take k=l.take (i+k) := by
  induction l generalizing i k with
  | nil=>cases i <;> cases k <;> rfl
  | cons a l ih=>
    cases i with
    | zero=>rw [Nat.zero_add]; rfl
    | succ i=>
      rw [Nat.succ_add]
      exact congrArg (List.cons a) (ih i k)

def cleanDyckTake (p:DyckWord) (i:Nat) (h:dyckUp p.toList i=dyckDown p.toList i) : DyckWord where
  toList:=p.toList.take i
  count_U_eq_count_D:=h
  count_D_le_count_U k:=by
    cases Nat.le_total k i with
    | inl hi=>rw [dyckTakeTakeBound p.toList i k hi]; exact p.count_D_le_count_U k
    | inr hi=>rw [dyckTakeAll (p.toList.take i) k (Nat.le_trans (dyckTakeLength p.toList i) hi)]; exact p.count_D_le_count_U i

theorem dyckLeftAddCancel (a b c:Nat) (h:a+b=a+c) : b=c := by
  induction a with
  | zero => exact (Nat.zero_add b).symm.trans (h.trans (Nat.zero_add c))
  | succ a ih => exact ih (Nat.succ.inj ((Nat.succ_add a b).symm.trans (h.trans (Nat.succ_add a c))))

theorem dyckLeftAddLeCancel (a b c:Nat) (h:a+b≤a+c) : b≤c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.le_of_succ_le_succ h)

def cleanDyckDrop (p:DyckWord) (i:Nat) (h:dyckUp p.toList i=dyckDown p.toList i) : DyckWord where
  toList:=p.toList.drop i
  count_U_eq_count_D:=by
    have eql:=p.count_U_eq_count_D
    rw [←dyckTakeDrop p.toList i,dyckCountAppend,dyckCountAppend] at eql
    exact dyckLeftAddCancel _ _ _ ((congrArg (fun x=>x+(p.toList.drop i).count U) h).symm.trans eql)
  count_D_le_count_U k:=by
    have hp:=p.count_D_le_count_U (i+k)
    rw [←dyckTakeDropPrefix p.toList i k,dyckCountAppend,dyckCountAppend] at hp
    rw [show (p.toList.take i).count U=(p.toList.take i).count D from h] at hp
    exact dyckLeftAddLeCancel _ _ _ hp

theorem dyckFirstLtCore (p:DyckWord) (h:p≠cleanDyckZero) : p.firstReturn<p.toList.length := by
  have hs:=dyckFirstSpec p
  apply Decidable.byContradiction; intro no
  have eq:p.firstReturn=p.toList.length := Nat.le_antisymm (Eq.mp (congrArg (Nat.le p.firstReturn) (Nat.zero_add _)) hs.high) (Nat.le_of_not_gt no)
  have pos:=dyckNonemptyLength p h
  have eq1:p.toList.length-1+1=p.toList.length := (Nat.add_comm _ _).trans (addSub pos)
  have lt:p.toList.length-1<p.firstReturn := Eq.mpr (congrArg (Nat.lt (p.toList.length-1)) eq) (Eq.mp (congrArg (Nat.lt (p.toList.length-1)) eq1) (Nat.lt_succ_self _))
  have miss:=hs.miss (p.toList.length-1) (Nat.zero_le _) lt
  have hit:dyckRetPred p (p.toList.length-1)=true := by
    apply decide_eq_true
    change (p.toList.take (p.toList.length-1+1)).count U=(p.toList.take (p.toList.length-1+1)).count D
    rw [eq1,dyckTakeFull]
    exact p.count_U_eq_count_D
  exact Bool.noConfusion (miss.symm.trans hit)

theorem dyckFirstHitCore (p:DyckWord) (h:p≠cleanDyckZero) : dyckUp p.toList (p.firstReturn+1)=dyckDown p.toList (p.firstReturn+1) :=
  of_decide_eq_true ((dyckFirstSpec p).hit (Eq.mpr (congrArg (Nat.lt p.firstReturn) (Nat.zero_add _)) (dyckFirstLtCore p h)))

theorem dyckFirstBeforeCore (p:DyckWord) (i:Nat) (h:i<p.firstReturn) : dyckDown p.toList (i+1)<dyckUp p.toList (i+1) := by
  have miss:dyckRetPred p i=false := (dyckFirstSpec p).miss i (Nat.zero_le _) h
  have ne:dyckUp p.toList (i+1)≠dyckDown p.toList (i+1) := fun eq=>Bool.noConfusion (miss.symm.trans (decide_eq_true eq))
  exact Nat.lt_of_le_of_ne (p.count_D_le_count_U (i+1)) ne.symm

theorem dyckFirstTakeNested (p:DyckWord) (h:p≠cleanDyckZero) : cleanDyckNested (cleanDyckTake p (p.firstReturn+1) (dyckFirstHitCore p h)) := by
  constructor
  · intro e
    have el:=congrArg (fun q:DyckWord=>q.toList.length) e
    change (p.toList.take (p.firstReturn+1)).length=0 at el
    rw [dyckTakeLenExact _ _ (dyckFirstLtCore p h)] at el
    exact Nat.noConfusion el
  · intro i hi hl
    change i<(p.toList.take (p.firstReturn+1)).length at hl
    rw [dyckTakeLenExact _ _ (dyckFirstLtCore p h)] at hl
    change ((p.toList.take (p.firstReturn+1)).take i).count D<((p.toList.take (p.firstReturn+1)).take i).count U
    rw [dyckTakeTakeBound _ _ _ (Nat.le_of_lt hl)]
    cases i with
    | zero=>exact False.elim (Nat.not_lt_zero _ hi)
    | succ i=>exact dyckFirstBeforeCore p i (Nat.lt_of_succ_lt_succ hl)

def cleanDyckInside (p:DyckWord) : DyckWord :=
  if h:p=cleanDyckZero then cleanDyckZero else cleanDyckDenest (cleanDyckTake p (p.firstReturn+1) (dyckFirstHitCore p h)) (dyckFirstTakeNested p h)

def cleanDyckOutside (p:DyckWord) : DyckWord :=
  if h:p=cleanDyckZero then cleanDyckZero else cleanDyckDrop p (p.firstReturn+1) (dyckFirstHitCore p h)
theorem dyckPartDecompositionValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (p:DyckWord) (h:p≠cleanDyckZero) :
    cleanDyckAdd (cleanDyckNest (cleanDyckInside p)) (cleanDyckOutside p)=p := by
  unfold cleanDyckInside cleanDyckOutside
  rw [dif_neg h,dif_neg h,dyckNestDenestValue app head last]
  exact dyckListExt _ _ (dyckTakeDrop p.toList (p.firstReturn+1))

theorem dyckPartSemiValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (p:DyckWord) (h:p≠cleanDyckZero) :
    (cleanDyckInside p).semilength+(cleanDyckOutside p).semilength+1=p.semilength := by
  have eq:=congrArg DyckWord.semilength (dyckPartDecompositionValue app head last p h)
  rw [dyckAddSemiValue app off,dyckNestSemiValue app off] at eq
  have e:(cleanDyckInside p).semilength+(cleanDyckOutside p).semilength+1=((cleanDyckInside p).semilength+1)+(cleanDyckOutside p).semilength :=
    (Nat.add_assoc _ _ _).trans ((congrArg ((cleanDyckInside p).semilength+·) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _).symm)
  exact e.trans eq

abbrev DyckPartBoundLaw := ∀ i o n,i+o+1=n→NPair (NLt i n) (NLt o n)

theorem dyckPartBoundValues (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (law:DyckPartBoundLaw) (p:DyckWord) (h:p≠cleanDyckZero) :
    (cleanDyckInside p).semilength<p.semilength ∧ (cleanDyckOutside p).semilength<p.semilength := by
  have he:=dyckPartSemiValue app head last off p h
  have pair:=law _ _ _ he
  constructor
  · apply Decidable.byContradiction; intro bad
    exact pair (fun a b=>bad ((nLtIff _ _).mp a))
  · apply Decidable.byContradiction; intro bad
    exact pair (fun a b=>bad ((nLtIff _ _).mp b))

theorem dyckSemiZeroEq (app:AppendLaw) (law:DyckLengthLaw) (p:DyckWord) (h:p.semilength=0) : p=cleanDyckZero := by
  have l:=dyckLengthValue app law p
  rw [h,Nat.mul_zero] at l
  apply dyckListExt
  cases eq:p.toList with
  | nil=>rfl
  | cons a l2=>exact False.elim (Nat.noConfusion (Eq.mp (congrArg (fun l=>0=l.length) eq) l))

theorem dyckInsideZeroValue (app:AppendLaw) (law:DyckLengthLaw) : cleanDyckInside cleanDyckZero=cleanDyckZero := by
  apply dyckSemiZeroEq app law
  unfold cleanDyckInside
  rw [dif_pos rfl]
  rfl

theorem dyckOutsideZeroValue (app:AppendLaw) (law:DyckLengthLaw) : cleanDyckOutside cleanDyckZero=cleanDyckZero := by
  apply dyckSemiZeroEq app law
  unfold cleanDyckOutside
  rw [dif_pos rfl]
  rfl
end Peanlib.ScopeListSum
