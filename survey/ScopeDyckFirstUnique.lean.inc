namespace Peanlib.ScopeListSum
open DyckStep
-- Full formula matching the PA receipt, including both proposed and actual searches.
abbrev DyckReturnUniq := ∀ c d e f L r R,NLe r L → DyckRetBefore c d e f r → DyckRetAt c d e f L r → NLt R L → DyckRetBefore c d e f R → DyckRetAt c d e f L R → r=R

theorem dyckFirstUniqueValue (app:AppendLaw) (law:DyckReturnUniq) (p:DyckWord) (r:Nat) (hr:r<p.toList.length)
    (miss:∀ i:Nat,i<r→dyckUp p.toList (i+1)≠dyckDown p.toList (i+1))
    (hit:dyckUp p.toList (r+1)=dyckDown p.toList (r+1)) : p.firstReturn=r := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  have sr:=dyckSearchWitness p c d e f ups downs
  have missCell:DyckRetBefore c d e f r := by
    intro i u v hi hu hv he
    have ile: NLe (i+1) p.toList.length := (nLeIff _ _).mpr (Nat.le_trans ((nLtIff _ _).mp hi) (Nat.le_of_lt hr))
    exact miss i ((nLtIff _ _).mp hi) ((cellUnique hu (ups (i+1) ile)).symm.trans (he.trans (cellUnique hv (downs (i+1) ile))))
  have hitCell:DyckRetAt c d e f p.toList.length r := by
    intro u v hrr hu hv
    have ile:NLe (r+1) p.toList.length := (nLtIff _ _).mpr hr
    exact (cellUnique hu (ups (r+1) ile)).trans (hit.trans (cellUnique hv (downs (r+1) ile)).symm)
  exact bad (law c d e f _ _ r sr.1 sr.2.1 sr.2.2 ((nLtIff _ _).mpr hr) missCell hitCell)

theorem dyckAppendNil (l:List DyckStep) : l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem dyckTakeAppendBound (l r:List DyckStep) (i:Nat) (h:i≤l.length) : (l++r).take i=l.take i := by
  rw [dyckTakeApp,subZero h]
  cases r <;> exact dyckAppendNil _

theorem dyckFirstAddValue (app:AppendLaw) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (p q:DyckWord) :
    (cleanDyckAdd p q).firstReturn=if p=cleanDyckZero then q.firstReturn else p.firstReturn := by
  by_cases h:p=cleanDyckZero
  · rw [if_pos h]
    cases h
    rfl
  · rw [if_neg h]
    have hret:=dyckReturnLtValue app ll p h
    apply dyckFirstUniqueValue app uniq
    · change p.firstReturn<(p.toList++q.toList).length
      rw [dyckLengthAppend]
      exact Nat.lt_of_lt_of_le hret (Nat.le_add_right _ _)
    · intro i hi
      change ((p.toList++q.toList).take (i+1)).count U≠((p.toList++q.toList).take (i+1)).count D
      rw [dyckTakeAppendBound p.toList q.toList _ (Nat.le_trans hi (Nat.le_of_lt hret))]
      exact (Nat.ne_of_lt (dyckReturnBeforeValue app bb p i hi)).symm
    · change ((p.toList++q.toList).take (p.firstReturn+1)).count U=((p.toList++q.toList).take (p.firstReturn+1)).count D
      rw [dyckTakeAppendBound p.toList q.toList _ hret]
      exact dyckReturnHitValue app ll hh p h

theorem dyckFirstNestValue (app:AppendLaw) (uniq:DyckReturnUniq) (p:DyckWord) :
    (cleanDyckNest p).firstReturn=p.toList.length+1 := by
  have hl:(cleanDyckNest p).toList.length=p.toList.length+1+1 := congrArg Nat.succ (dyckLengthAppend p.toList [D])
  apply dyckFirstUniqueValue app uniq
  · exact Eq.mpr (congrArg (Nat.lt (p.toList.length+1)) hl) (Nat.lt_succ_self _)
  · intro i hi
    change ((cleanDyckNest p).toList.take (i+1)).count U≠((cleanDyckNest p).toList.take (i+1)).count D
    rw [dyckNestedCount p i (Nat.le_of_lt_succ hi) U,dyckNestedCount p i (Nat.le_of_lt_succ hi) D]
    exact (Nat.ne_of_lt (Nat.lt_succ_of_le (p.count_D_le_count_U i))).symm
  · change ((cleanDyckNest p).toList.take (p.toList.length+1+1)).count U=((cleanDyckNest p).toList.take (p.toList.length+1+1)).count D
    rw [←hl,dyckTakeFull]
    exact (cleanDyckNest p).count_U_eq_count_D
end Peanlib.ScopeListSum
