namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckDropLastRebuild (l:List DyckStep) (h:l≠[]) : l.dropLast++[l.getLast h]=l := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact congrArg (List.cons a) (ih (fun e=>nomatch e))

theorem dyckDropLastTake (l:List DyckStep) : l.dropLast=l.take (l.length-1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact congrArg (List.cons a) ih

theorem dyckHeadCore (p:DyckWord) (h:p.toList≠[]) : p.toList.head h=U := by
  rcases p with ⟨l,bal,pre⟩
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l =>
    cases a with
    | U => rfl
    | D => exact False.elim (Nat.not_succ_le_zero _ (pre 1))

theorem dyckLastCore (p:DyckWord) (h:p.toList≠[]) : p.toList.getLast h=D := by
  cases e:p.toList.getLast h with
  | D => rfl
  | U =>
    have hbuild:=dyckDropLastRebuild p.toList h
    rw [e] at hbuild
    have hbal:=p.count_U_eq_count_D
    rw [←hbuild,dyckCountAppend,dyckCountAppend] at hbal
    have hp:=p.count_D_le_count_U (p.toList.length-1)
    rw [←dyckDropLastTake] at hp
    change p.toList.dropLast.count U+1=p.toList.dropLast.count D at hbal
    exact False.elim (Nat.not_lt_of_ge hp (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hbal))

theorem dyckNonemptyFromNeZero (p:DyckWord) (h:p≠cleanDyckZero) : p.toList≠[] := fun e=>h (dyckListExt p cleanDyckZero e)

theorem dyckEndsValue (l:List DyckStep) (h:l≠[]) (hd:l.head h=U) (tl:l.getLast h=D) : U::(l.dropLast.tail++[D])=l := by
  cases l with
  | nil => exact False.elim (h rfl)
  | cons a l =>
    change a=U at hd
    cases hd
    cases l with
    | nil => cases tl
    | cons b l =>
      change (b::l).getLast (fun e=>nomatch e)=D at tl
      change U::((b::l).dropLast++[D])=U::b::l
      exact congrArg (List.cons U) ((congrArg (fun x=>(b::l).dropLast++[x]) tl.symm).trans (dyckDropLastRebuild (b::l) (fun e=>nomatch e)))

theorem dyckDecomposeCore (p:DyckWord) (h:p≠cleanDyckZero) : U::(p.toList.dropLast.tail++[D])=p.toList :=
  dyckEndsValue p.toList (dyckNonemptyFromNeZero p h) (dyckHeadCore p _) (dyckLastCore p _)

theorem dyckDecomposeValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (p:DyckWord) (h:p≠cleanDyckZero) : U::(p.toList.dropLast.tail++[D])=p.toList :=
  dyckEndsValue p.toList (dyckNonemptyFromNeZero p h) (dyckHeadValue app head p _) (dyckLastValue app last p _)

theorem dyckTakeAll (l:List DyckStep) (i:Nat) (hi:l.length≤i) : l.take i=l := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih =>
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hi)
    | succ i => exact congrArg (List.cons a) (ih i (Nat.le_of_succ_le_succ hi))

def cleanDyckDenest (p:DyckWord) (hn:cleanDyckNested p) : DyckWord where
  toList:=p.toList.dropLast.tail
  count_U_eq_count_D:=by
    have he:=p.count_U_eq_count_D
    rw [←dyckDecomposeCore p hn.1,dyckCountCons,dyckCountCons,dyckCountAppend,dyckCountAppend] at he
    change (p.toList.dropLast.tail.count U+0)+1=(p.toList.dropLast.tail.count D+1)+0 at he
    exact Nat.succ.inj he
  count_D_le_count_U i:=by
    let l:=p.toList.dropLast.tail
    by_cases h:l.length≤i
    · rw [dyckTakeAll l i h]
      have he:=p.count_U_eq_count_D
      rw [←dyckDecomposeCore p hn.1,dyckCountCons,dyckCountCons,dyckCountAppend,dyckCountAppend] at he
      change (l.count U+0)+1=(l.count D+1)+0 at he
      exact Nat.le_of_eq (Nat.succ.inj he).symm
    · have hi:i<l.length := Nat.lt_of_not_ge h
      have he:p.toList=U::(l++[D]) := (dyckDecomposeCore p hn.1).symm
      have hl:p.toList.length=l.length+1+1 := (congrArg List.length he).trans (congrArg Nat.succ (dyckLengthAppend l [D]))
      have hL:i+1<p.toList.length := Eq.mpr (congrArg (Nat.lt (i+1)) hl) (Nat.lt_trans (Nat.succ_lt_succ hi) (Nat.lt_succ_self _))
      have hp := hn.2 (Nat.zero_lt_succ i) hL
      change (p.toList.take (i+1)).count D<(p.toList.take (i+1)).count U at hp
      rw [he] at hp
      change (U::(l++[D]).take i).count D<(U::(l++[D]).take i).count U at hp
      rw [dyckCountCons,dyckCountCons,dyckTakeApp,dyckCountAppend,dyckCountAppend,subZero (Nat.le_of_lt hi)] at hp
      change (l.take i).count D < (l.take i).count U+1 at hp
      exact Nat.le_of_lt_succ hp

theorem dyckNestDenestValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (p:DyckWord) (hn:cleanDyckNested p) : cleanDyckNest (cleanDyckDenest p hn)=p :=
  dyckListExt _ _ (dyckDecomposeValue app head last p hn.1)
end Peanlib.ScopeListSum
