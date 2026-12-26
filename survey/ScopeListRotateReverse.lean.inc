namespace Peanlib.ScopeListSum
universe u
abbrev RotReverseIndex := ∀ m n r d i j li lj x,RGraphPA n m r→r+d=m→i+li+1=m→j+lj+1=m→RGraphPA (i+d) m j→RGraphPA (li+n) m x→x=lj

theorem rotRevAuxLen {α:Type u} (l r:List α) : (l.reverseAux r).length=l.length+r.length := by
  induction l generalizing r with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (ih (a::r)).trans (Nat.succ_add _ _).symm
theorem rotRevLen {α:Type u} (l:List α) : l.reverse.length=l.length := rotRevAuxLen l []
theorem rotRevAuxInv {α:Type u} (l r:List α) : (l.reverseAux r).reverse=r.reverse++l := by
  induction l generalizing r with
  | nil=>exact (rotAppendNil _).symm
  | cons a l ih=>
    change (l.reverseAux (a::r)).reverse=r.reverse++(a::l)
    rw [ih (a::r),rotReverseCons,rotAppendAssoc]
    rfl
theorem rotRevInv {α:Type u} (l:List α) : l.reverse.reverse=l := rotRevAuxInv l []

theorem rotCompWitness (i m:Nat) (hi:i<m) : i+(m-(i+1))+1=m := by
  exact (Nat.add_right_comm i (m-(i+1)) 1).trans (addSub hi)

theorem rotRevGet {α:Type u} (l:List α) (i j:Nat) (e:i+j+1=l.length) : l.reverse.rotGetOpt i=l.rotGetOpt j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.noConfusion e)
  | cons a l ih=>
    cases j with
    | zero=>
      have h:i=l.length:=Nat.succ.inj e
      rw [rotReverseCons,h,←rotRevLen l]
      exact rotGetAppendAt l.reverse [a] 0
    | succ j=>
      have h:i+j+1=l.length:=Nat.succ.inj e
      have hi:i<l.length:=Eq.mpr (congrArg (fun z=>i<z) h.symm) (Nat.succ_le_succ (Nat.le_add_right i j))
      have hr:i<l.reverse.length:=(rotRevLen l).symm ▸ hi
      rw [rotReverseCons,rotGetAppendLeft _ _ _ hr]
      exact ih i j h

theorem rotReverseValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (rev:RotReverseIndex) (l:List α) (n:Nat) :
    (l.rotate n).reverse=l.reverse.rotate (l.length-n%l.length) := by
  apply rotExtOpt
  intro i
  let m:=l.length
  let r:=n%m
  let d:=m-r
  by_cases hi:i<m
  · have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    have ed:r+d=m:=addSub (Nat.le_of_lt (Nat.mod_lt _ hm))
    let j:=(i+d)%m
    have hj:j<m:=Nat.mod_lt _ hm
    let li:=m-(i+1)
    let lj:=m-(j+1)
    have e1:i+li+1=m:=rotCompWitness i m hi
    have e2:j+lj+1=m:=rotCompWitness j m hj
    have hli:li<l.length:=Eq.mpr (congrArg (fun z=>li<z) e1.symm) (Nat.succ_le_succ (Nat.le_add_left li i))
    have p:(li+n)%m=lj:=rev m n r d i j li lj _ (remGraphPA _ _) ed e1 e2 (remGraphPA _ _) (remGraphPA _ _)
    have ea:i+li+1=(l.rotate n).length:=e1.trans (rotLengthValue l n).symm
    have hb:i<l.reverse.length:=(rotRevLen l).symm ▸ hi
    rw [rotRevGet (l.rotate n) i li ea,rotGetValue small red wrap l n li hli,rotGetValue small red wrap l.reverse d i hb,rotRevLen]
    change l.rotGetOpt ((li+n)%m)=l.reverse.rotGetOpt j
    rw [p,rotRevGet l j lj e2]
  · have h:m≤i:=Nat.le_of_not_gt hi
    have hl:(l.rotate n).reverse.length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotRevLen (l.rotate n)).trans (rotLengthValue l n))) h
    have hr:(l.reverse.rotate d).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotLengthValue l.reverse d).trans (rotRevLen l))) h
    rw [rotOptNone _ _ hl,rotOptNone _ _ hr]

theorem rotReverseOther {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (rev:RotReverseIndex) (l:List α) (n:Nat) :
    l.reverse.rotate n=(l.rotate (l.length-n%l.length)).reverse := by
  have e:=rotReverseValue small red wrap rev l.reverse n
  rw [rotRevLen,rotRevInv] at e
  exact (rotRevInv (l.reverse.rotate n)).symm.trans (congrArg List.reverse e)

theorem rotIsReverse {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (rev:RotReverseIndex) {l r:List α} (h:l.IsRotated r) : l.reverse.IsRotated r.reverse := by
  obtain ⟨n,e⟩:=h
  exact ⟨l.length-n%l.length,(rotReverseValue small red wrap rev l n).symm.trans (congrArg List.reverse e)⟩
end Peanlib.ScopeListSum
