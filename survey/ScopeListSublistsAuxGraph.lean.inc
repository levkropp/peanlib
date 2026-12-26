
namespace Peanlib.ScopeListSum
universe u v w
def subChoiceTrace {α:Type u} : List α→Nat→List (List α)
  | _,0=>[[]]
  | [],_+1=>[]
  | a::l,k+1=>subChoiceTrace l (k+1)++(subChoiceTrace l k).map (List.cons a)
theorem subChoiceAuxPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (l:List α) (k:Nat) (f:List α→β) (r:List β) :
    List.sublistsLenAux k l f r=(subChoiceTrace l k).map f++r := by
  induction l generalizing k f r with
  | nil=>cases k <;> rfl
  | cons a l ih=>
    cases k with
    | zero=>rfl
    | succ k=>
      change List.sublistsLenAux (k+1) l f (List.sublistsLenAux k l (f∘List.cons a) r)=_
      rw [subChoiceTrace,ih k (f∘List.cons a),ih (k+1) f,permAuxMapAppendCF,basicMapComposePA shift unshift zero]
      exact (basicAppendAssocPA shift zero _ _ _).symm
theorem subChoiceAuxAppendPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (k:Nat) (l:List α) (f:List α→β) (g:β→γ) (r:List β) (s:List γ) :
    List.sublistsLenAux k l (g∘f) (r.map g++s)=(List.sublistsLenAux k l f r).map g++s := by
  rw [subChoiceAuxPA shift unshift zero l k (g∘f) _,subChoiceAuxPA shift unshift zero l k f r,permAuxMapAppendCF,basicMapComposePA shift unshift zero]
  exact (basicAppendAssocPA shift zero _ _ _).symm
theorem subChoiceLenPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (k:Nat) :
    List.sublistsLen k l=subChoiceTrace l k := by
  change List.sublistsLenAux k l id []=_
  rw [subChoiceAuxPA shift unshift zero,permMapIdCF,basicAppendNilRightPA shift zero]
theorem subChoiceAuxEqPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (l:List α) (k:Nat) (f:List α→β) (r:List β) :
    List.sublistsLenAux k l f r=(List.sublistsLen k l).map f++r := by
  rw [subChoiceAuxPA shift unshift zero,subChoiceLenPA shift unshift zero]
theorem subChoiceZeroPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (l:List α) (f:List α→β) (r:List β) :
    List.sublistsLenAux 0 l f r=f []::r := by
  rw [subChoiceAuxPA shift unshift zero]
  cases l <;> rfl
theorem subChoiceLenZeroPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    List.sublistsLen 0 l=[[]] := by
  rw [subChoiceLenPA shift unshift zero]
  cases l <;> rfl
theorem subChoiceLenConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (k:Nat) (a:α) (l:List α) :
    List.sublistsLen (k+1) (a::l)=List.sublistsLen (k+1) l++(List.sublistsLen k l).map (List.cons a) := by
  rw [subChoiceLenPA shift unshift zero (a::l),subChoiceLenPA shift unshift zero l (k+1),subChoiceLenPA shift unshift zero l k]
  rfl
theorem subPrimeAuxMapPA {α:Type u} (shift:VecShift) (zero:VecZero) (a:α) (r₁ r₂:List (List α)) :
    List.sublists'Aux a r₁ r₂=r₂++r₁.map (List.cons a) := by
  induction r₁ generalizing r₂ with
  | nil=>exact (basicAppendNilRightPA shift zero _).symm
  | cons b r₁ ih=>
    change List.sublists'Aux a r₁ (r₂++[a::b])=r₂++(a::b)::r₁.map (List.cons a)
    rw [ih]
    exact basicAppendAssocPA shift zero r₂ [a::b] _
theorem subDropHeadPA {α:Type u} (unshift:VecUnshift) (l:List α) (j:Nat) (h:j<l.length) :
    l.drop j=l.get ⟨j,h⟩::l.drop (j+1) := by
  induction l generalizing j with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases j with
    | zero=>rfl
    | succ j=>exact ih j ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem subDropAllCF {α:Type u} (l:List α) : l.drop l.length=[] := by
  induction l with | nil=>rfl | cons a l ih=>exact ih
theorem subPushCF {α:Type u} (xs:Array α) (a:α) : (xs.push a).toList=xs.toList++[a] := by
  cases xs with
  | mk l=>
    change l.concat a=l++[a]
    induction l with
    | nil=>rfl
    | cons b l ih=>exact congrArg (List.cons b) ih
def subPushStep {α:Type u} (a:α) (acc:Array (List α)) (l:List α) : Id (Array (List α)) := acc.push (a::l)
theorem subArrayLoopPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (a:α) (xs:Array (List α)) (i j:Nat) (acc:Array (List α)) (h:j+i=xs.size) :
    ((Array.foldlM.loop (m:=Id) (subPushStep a) xs xs.size (Nat.le_refl _) i j acc).run).toList
       =acc.toList++((xs.toList.drop j).map (List.cons a)) := by
  induction i generalizing j acc with
  | zero=>
    have hj:j=xs.size:=h
    have hn:¬j<xs.size:=fun he=>Nat.lt_irrefl j (Eq.mp (congrArg (fun z=>j<z) hj.symm) he)
    unfold Array.foldlM.loop
    rw [dif_neg hn]
    have hd:xs.toList.drop j=[]:=hj.symm ▸ subDropAllCF xs.toList
    rw [hd]
    exact (basicAppendNilRightPA shift zero _).symm
  | succ i ih=>
    have hlt:j<xs.size:=h ▸ Nat.lt_succ_of_le (Nat.le_add_right j i)
    unfold Array.foldlM.loop
    rw [dif_pos hlt]
    change ((Array.foldlM.loop (m:=Id) (subPushStep a) xs xs.size (Nat.le_refl _) i (j+1) (acc.push (a::xs[j]))).run).toList=_
    have hn:j+1+i=xs.size:=(Nat.succ_add j i).trans h
    have eq:=subDropHeadPA unshift xs.toList j hlt
    change xs.toList.drop j=xs[j]::xs.toList.drop (j+1) at eq
    rw [ih (j+1) (acc.push (a::xs[j])) hn,subPushCF,eq]
    exact basicAppendAssocPA shift zero acc.toList [a::xs[j]] _
theorem subArrayFoldPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (a:α) (xs acc:Array (List α)) :
    (xs.foldl (fun r l=>r.push (a::l)) acc).toList=acc.toList++xs.toList.map (List.cons a) := by
  unfold Array.foldl Array.foldlM
  rw [dif_pos (Nat.le_refl xs.size)]
  change ((Array.foldlM.loop (m:=Id) (subPushStep a) xs xs.size (Nat.le_refl _) xs.size 0 acc).run).toList=_
  exact subArrayLoopPA shift unshift zero a xs xs.size 0 acc (Nat.zero_add _)
theorem subPrimeAuxArrayPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (r₁ r₂:List (List α)) :
    List.sublists'Aux a r₁ r₂=(r₁.toArray.foldl (fun r l=>r.push (a::l)) r₂.toArray).toList :=
  (subPrimeAuxMapPA shift zero a r₁ r₂).trans (subArrayFoldPA shift unshift zero a r₁.toArray r₂.toArray).symm
theorem subPrimeFoldPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    l.sublists'=l.foldr (fun a r=>List.sublists'Aux a r r) [[]] := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    let f:=fun (a:α) (r:Array (List α))=>r.foldl (fun r l=>r.push (a::l)) r
    change (f a (l.foldr f #[[]])).toList=List.sublists'Aux a (l.foldr (fun a r=>List.sublists'Aux a r r) [[]]) (l.foldr (fun a r=>List.sublists'Aux a r r) [[]])
    change (l.foldr f #[[]]).toList=l.foldr (fun a r=>List.sublists'Aux a r r) [[]] at ih
    rw [subPrimeAuxMapPA shift zero,←ih]
    exact subArrayFoldPA shift unshift zero a _ _
theorem subPrimeNilPA {α:Type u} (shift:VecShift) (zero:VecZero) :
    ([]:List α).sublists'=[[]] := by
  apply basicExtGetPA shift zero _ _ rfl
  intro i hi _
  cases i with
  | zero=>rfl
  | succ i=>exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ hi))
theorem subPrimeSingletonPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) :
    [a].sublists'=[[],[a]] := by
  rw [subPrimeFoldPA shift unshift zero]
  change List.sublists'Aux a [[]] [[]]=_
  rw [subPrimeAuxMapPA shift zero]
  rfl
end Peanlib.ScopeListSum
