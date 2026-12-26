namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckCountAppend (s:DyckStep) (l r:List DyckStep) : (l++r).count s=l.count s+r.count s := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih =>
    change (a::(l++r)).count s=(a::l).count s+r.count s
    rw [dyckCountCons,dyckCountCons,ih,Nat.add_assoc,Nat.add_assoc,Nat.add_comm (r.count s) (dyckFlag s a)]

theorem dyckTakeApp (l r:List DyckStep) (i:Nat) : (l++r).take i=l.take i++r.take (i-l.length) := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih =>
    cases i with
    | zero => rw [Nat.zero_sub]; cases r <;> rfl
    | succ i =>
      change a::(l++r).take i=a::(l.take i++r.take (i+1-(l.length+1)))
      rw [Nat.succ_sub_succ,ih]

def cleanDyckAdd (p q:DyckWord) : DyckWord where
  toList:=p.toList++q.toList
  count_U_eq_count_D:=by rw [dyckCountAppend,dyckCountAppend,p.count_U_eq_count_D,q.count_U_eq_count_D]
  count_D_le_count_U i:=by
    rw [dyckTakeApp,dyckCountAppend,dyckCountAppend]
    exact Nat.add_le_add (p.count_D_le_count_U _) (q.count_D_le_count_U _)

theorem dyckTakeLength (l:List DyckStep) (i:Nat) : (l.take i).length≤i := by
  induction l generalizing i with
  | nil => cases i <;> exact Nat.zero_le _
  | cons a l ih =>
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact Nat.succ_le_succ (ih i)

theorem dyckTakeSingleton (s:DyckStep) (i:Nat) : ([D].take i).count s≤1 := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => cases i <;> cases s <;> first | exact Nat.zero_le _ | exact Nat.le_refl _

def cleanDyckNest (p:DyckWord) : DyckWord where
  toList:=U::(p.toList++[D])
  count_U_eq_count_D:=by
    rw [dyckCountCons,dyckCountCons,dyckCountAppend,dyckCountAppend,p.count_U_eq_count_D]
    change (p.toList.count D+0)+1=(p.toList.count D+1)+0
    rfl
  count_D_le_count_U i:=by
    cases i with
    | zero => exact Nat.le_refl _
    | succ i =>
      change (U::(p.toList++[D]).take i).count D≤(U::(p.toList++[D]).take i).count U
      rw [dyckCountCons,dyckCountCons,dyckTakeApp,dyckCountAppend,dyckCountAppend]
      change (p.toList.take i).count D + ([D].take (i-p.toList.length)).count D ≤ (p.toList.take i).count U + ([D].take (i-p.toList.length)).count U + 1
      have l:=Nat.add_le_add (p.count_D_le_count_U i) (dyckTakeSingleton D (i-p.toList.length))
      exact Nat.le_trans l (Nat.add_le_add_right (Nat.le_add_right _ _) 1)

theorem dyckMapCount (s:DyckStep) (l:List DyckStep) : sumNat (l.map (dyckFlag s))=l.count s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change dyckFlag s a+sumNat (l.map (dyckFlag s))=(a::l).count s
    rw [ih,dyckCountCons,Nat.add_comm]

theorem dyckCountGoApp (s:DyckStep) (l r:List DyckStep) (h:Nat) :
    List.countP.go (fun a=>a==s) (l++r) h=List.countP.go (fun a=>a==s) r (List.countP.go (fun a=>a==s) l h) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => cases a <;> cases s <;> first | exact ih (h+1) | exact ih h

theorem dyckMapScanGo (s:DyckStep) (l:List DyckStep) (h:Nat) :
    scan (l.map (dyckFlag s)) h (l.map (dyckFlag s)).length=List.countP.go (fun a=>a==s) l h := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih =>
    change scan (dyckFlag s a::l.map (dyckFlag s)) h ((l.map (dyckFlag s)).length+1)=_
    rw [scanCons]
    cases a <;> cases s <;> first | exact ih (h+1) | exact ih h

abbrev DyckOffsetLaw := ∀ a b c d n h s t,Cell a b 0 h→Cell c d 0 0→Cell a b n s→Cell c d n t→OffsetStep a b c d n→s=h+t

theorem dyckAppendValue (app:AppendLaw) (law:DyckOffsetLaw) (s:DyckStep) (l r:List DyckStep) : (l++r).count s=l.count s+r.count s := by
  apply Decidable.byContradiction; intro bad
  let h:=l.count s
  let row:=r.map (dyckFlag s)
  apply withOffsetTables app row h
  intro a b c d first first' last last' step
  have eq:=law a b c d row.length h (scan row h row.length) (scan row 0 row.length) first first' last last' step
  have e1:scan row 0 row.length=r.count s := dyckMapScanGo s r 0
  have e2:scan row h row.length=(l++r).count s := (dyckMapScanGo s r h).trans (dyckCountGoApp s l r 0).symm
  exact bad (e2.symm.trans (eq.trans (congrArg (h+·) e1)))
theorem dyckAddSemiValue (app:AppendLaw) (law:DyckOffsetLaw) (p q:DyckWord) : (cleanDyckAdd p q).semilength=p.semilength+q.semilength := dyckAppendValue app law U p.toList q.toList

theorem dyckNestSemiValue (app:AppendLaw) (law:DyckOffsetLaw) (p:DyckWord) : (cleanDyckNest p).semilength=p.semilength+1 := by
  change (U::(p.toList++[D])).count U=p.toList.count U+1
  rw [dyckCountCons,dyckAppendValue app law]
  rfl

theorem dyckNestNeZeroValue (app:AppendLaw) (law:DyckOffsetLaw) (p:DyckWord) : cleanDyckNest p≠cleanDyckZero := by
  intro e
  have h: p.semilength+1=0 := (dyckNestSemiValue app law p).symm.trans (congrArg DyckWord.semilength e)
  exact Nat.noConfusion h
end Peanlib.ScopeListSum
