
namespace Peanlib.ScopeListSum
universe u v
theorem subRangeLen (n:Nat) : (List.range n).length=n := (sortRangeLoopLen n []).trans (Nat.add_zero n)
theorem subRangeSuccMapPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) :
    List.range (n+1)=0::(List.range n).map Nat.succ := by
  have hl:(0::(List.range n).map Nat.succ).length=n+1:=congrArg Nat.succ ((basicMapLengthCF Nat.succ _).trans (subRangeLen n))
  apply basicExtGetPA shift zero _ _ ((subRangeLen (n+1)).trans hl.symm)
  intro i hi hj
  rw [sortRangeGet]
  cases i with
  | zero=>rfl
  | succ i=>
    have hm:i<((List.range n).map Nat.succ).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
    change i+1=((List.range n).map Nat.succ).get ⟨i,hm⟩
    have hr:i<(List.range n).length:=basicMapLengthCF Nat.succ _ ▸ hm
    rw [←basicMapReadPA unshift Nat.succ _ i hr hm,sortRangeGet]
theorem subRangeAppendPA (shift:VecShift) (zero:VecZero) (n:Nat) :
    List.range (n+1)=List.range n++[n] := by
  have e:(List.range n++[n]).length=n+1:=(rotAppendLen _ _).trans (congrArg (fun z=>z+1) (subRangeLen n))
  apply basicExtGetPA shift zero _ _ ((subRangeLen (n+1)).trans e.symm)
  intro i hi hj
  have hb:i<n+1:=subRangeLen (n+1) ▸ hi
  apply Option.some.inj
  rw [←rotGetSome _ i hi,←rotGetSome _ i hj]
  have el: (List.range (n+1)).rotGetOpt i=some i:=sortRangeLoopOpt (n+1) [] i hb
  rw [el]
  by_cases h:i<n
  · have hr:i<(List.range n).length:=(subRangeLen n).symm ▸ h
    rw [rotGetAppendLeft _ _ i hr]
    exact (sortRangeLoopOpt n [] i h).symm
  · have he:i=n:=Nat.le_antisymm (Nat.le_of_lt_succ hb) (Nat.le_of_not_gt h)
    subst i
    have eq:n=(List.range n).length+0:=(subRangeLen n).symm
    exact ((congrArg (List.rotGetOpt (List.range n++[n])) eq).trans (rotGetAppendAt (List.range n) [n] 0)).symm
theorem subChoiceNoLongPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (k:Nat) (h:l.length<k) :
    List.sublistsLen k l=[] := by
  rw [subChoiceLenPA shift unshift zero]
  induction l generalizing k with
  | nil=>cases k with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ k=>rfl
  | cons a l ih=>
    cases k with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ k=>
      have h0:l.length<k:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))
      rw [subChoiceTrace,ih k h0,ih (k+1) (Nat.lt_trans h0 (Nat.lt_succ_self k))]
      rfl
theorem permFlatSplitPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (l:List α) (f g:α→List β) :
    (l.flatMap fun x=>f x++g x).Perm (l.flatMap f++l.flatMap g) := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    change ((f a++g a)++l.flatMap (fun x=>f x++g x)).Perm ((f a++l.flatMap f)++(g a++l.flatMap g))
    apply ((ih.append_left (f a++g a))).trans
    rw [basicAppendAssocPA shift zero,basicAppendAssocPA shift zero]
    apply List.Perm.append_left
    rw [←basicAppendAssocPA shift zero,←basicAppendAssocPA shift zero]
    exact (permAppendCommCF (g a) (l.flatMap f)).append_right _

theorem subPartMapCF {α:Type u} {β:Type v} (f:α→β) {l r:List α} (p:l.Perm r) :
    (l.map f).Perm (r.map f) := by
  induction p with
  | nil=>exact .nil
  | cons a p ih=>exact .cons (f a) ih
  | swap a b l=>exact .swap (f a) (f b) (l.map f)
  | trans p q ih1 ih2=>exact .trans ih1 ih2
theorem subRangeChoicePermPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    ((List.range (l.length+1)).flatMap fun n=>List.sublistsLen n l).Perm l.sublists' := by
  induction l with
  | nil=>exact List.Perm.cons [] List.Perm.nil
  | cons a l ih=>
    let n:=l.length+1
    let f:=fun k=>List.sublistsLen (k+1) l
    let g:=fun k=>(List.sublistsLen k l).map (List.cons a)
    let ys:=List.range n
    have e0:((List.range ((a::l).length+1)).flatMap fun k=>List.sublistsLen k (a::l))=[]::ys.flatMap (fun k=>f k++g k) := by
      change ((List.range (n+1)).flatMap fun k=>List.sublistsLen k (a::l))=_
      rw [subRangeSuccMapPA shift unshift zero]
      change List.sublistsLen 0 (a::l)++((List.range n).map Nat.succ).flatMap (fun k=>List.sublistsLen k (a::l))=_
      rw [subChoiceLenZeroPA shift unshift zero,subFlatMapInputPA shift zero]
      apply congrArg (List.cons [])
      exact subFlatCongrPA shift unshift zero _ _ ys (fun k _=>subChoiceLenConsPA shift unshift zero k a l)
    have e1:([]::ys.flatMap f)=ys.flatMap (fun k=>List.sublistsLen k l) := by
      have ea:((List.range (n+1)).flatMap fun k=>List.sublistsLen k l)=[]::ys.flatMap f := by
        rw [subRangeSuccMapPA shift unshift zero]
        change List.sublistsLen 0 l++((List.range n).map Nat.succ).flatMap (fun k=>List.sublistsLen k l)=_
        rw [subChoiceLenZeroPA shift unshift zero,subFlatMapInputPA shift zero]
        rfl
      have eb:((List.range (n+1)).flatMap fun k=>List.sublistsLen k l)=ys.flatMap (fun k=>List.sublistsLen k l) := by
        rw [subRangeAppendPA shift zero,subFlatAppendPA shift zero]
        change ys.flatMap (fun k=>List.sublistsLen k l)++(List.sublistsLen n l++[])=_
        rw [subChoiceNoLongPA shift unshift zero l n (Nat.lt_succ_self _)]
        exact basicAppendNilRightPA shift zero _
      exact ea.symm.trans eb
    have e2:ys.flatMap g=(ys.flatMap (fun k=>List.sublistsLen k l)).map (List.cons a) :=
      (subFlatMapOutPA shift zero (fun k=>List.sublistsLen k l) (List.cons a) ys).symm
    rw [e0,subPrimeConsPA shift unshift zero]
    have hp:((ys.flatMap fun k=>f k++g k)).Perm (ys.flatMap f++ys.flatMap g):=permFlatSplitPA shift zero ys f g
    apply (hp.cons []).trans
    change (([]::ys.flatMap f)++ys.flatMap g).Perm _
    rw [e1,e2]
    exact List.Perm.append ih (subPartMapCF (List.cons a) ih)
end Peanlib.ScopeListSum
