namespace Peanlib.ScopeListSum
universe u v

theorem vecTailConsValue {α:Type u} {n:Nat} (outside:VecOutside) (shift:VecShift) (a:α) (v:Vect α n) :
    (List.Vector.cons a v).tail=v := by
  apply vecExt outside
  intro i
  exact (vecTailGetValue shift (List.Vector.cons a v) i).trans (vecConsSuccValue shift a v i)

theorem vecHeadConsValue {α:Type u} {n:Nat} (zero:VecZero) (a:α) (v:Vect α n) :
    (List.Vector.cons a v).head=a :=
  (vecHeadValue zero _).symm.trans (vecConsHeadValue zero a v)

theorem vecMapNilValue {α:Type u} {β:Type v} (outside:VecOutside) (f:α→β) : vecMap f List.Vector.nil=List.Vector.nil :=
  vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))

theorem vecMapConsValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (a:α) (v:Vect α n) :
    vecMap f (List.Vector.cons a v)=List.Vector.cons (f a) (vecMap f v) := by
  apply vecExt outside
  intro i
  obtain ⟨j,jh⟩:=i
  cases j with
  | zero=>
    rw [vecMapGet len]
    exact (congrArg f (vecConsHeadValue zero a v)).trans (vecConsHeadValue zero (f a) (vecMap f v)).symm
  | succ j=>
    let k:Fin n:=⟨j,(nLtIff _ _).mp (unshift n j ((nLtIff _ _).mpr jh))⟩
    change (vecMap f (List.Vector.cons a v)).get k.succ=(List.Vector.cons (f a) (vecMap f v)).get k.succ
    rw [vecMapGet len,vecConsSuccValue shift,vecConsSuccValue shift,vecMapGet len]

theorem vecToListMkValue {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (l:List α) (h:l.length=n) :
    (show Vect α n from ⟨l,h⟩).toList=l := by
  let v:Vect α n:=⟨l,h⟩
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · change v.val.rotGetOpt i=l.rotGetOpt i
    exact (vecOptChecked len v i hi).trans (rotGetSome l i (h.symm ▸ hi)).symm
  · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun e=>hi ((nLtIff _ _).mp e)))
    exact (rotOptNone _ _ ((vecLenValue len v).symm ▸ hn)).trans (rotOptNone l i (h.symm ▸ hn)).symm

theorem rotTakeAllOfLe {α:Type u} (l:List α) (n:Nat) (h:l.length≤n) : l.take n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>cases n with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n=>exact congrArg (List.cons a) (ih n (Nat.le_of_succ_le_succ h))

theorem vecMinRight {x y:Nat} (h:y≤x) : min x y=y := by
  by_cases g:x≤y
  · exact (Nat.min_eq_left g).trans (Nat.le_antisymm g h)
  · exact if_neg g

theorem vecTakeLen {α:Type u} (l:List α) (i:Nat) : (l.take i).length=min i l.length := by
  by_cases h:i≤l.length
  · rw [Nat.min_eq_left h]
    exact rotTakeLen l i h
  · have h':l.length≤i:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [vecMinRight h',rotTakeAllOfLe l i h']

def vecAppend {α:Type u} {n m:Nat} (v:Vect α n) (r:Vect α m) : Vect α (n+m) :=
  ⟨v.val++r.val,(rotAppendLen _ _).trans ((congrArg (fun z=>z+r.val.length) v.property).trans (congrArg (n+·) r.property))⟩
def vecDrop {α:Type u} {n:Nat} (i:Nat) (v:Vect α n) : Vect α (n-i) :=
  ⟨v.val.drop i,(rotDropLen _ _).trans (congrArg (·-i) v.property)⟩
def vecTake {α:Type u} {n:Nat} (i:Nat) (v:Vect α n) : Vect α (min i n) :=
  ⟨v.val.take i,(vecTakeLen _ _).trans (congrArg (min i) v.property)⟩

theorem vecAppendGetLeft {α:Type u} {n m:Nat} (len:VecLenUnique) (left:VecAppendLeft) (v:Vect α n) (r:Vect α m) (i:Fin n) :
    (vecAppend v r).get ⟨i.val,(nLtIff _ _).mp (left n m i.val ((nLtIff _ _).mpr i.isLt))⟩=v.get i := by
  have hi:i.val<n+m:=(nLtIff _ _).mp (left n m i.val ((nLtIff _ _).mpr i.isLt))
  apply Option.some.inj
  rw [←vecOptChecked len (vecAppend v r) i.val hi,←vecOptChecked len v i.val i.isLt]
  exact rotGetAppendLeft v.val r.val i.val ((vecLenValue len v).symm ▸ i.isLt)

theorem vecAppendGetRight {α:Type u} {n m:Nat} (len:VecLenUnique) (right:VecAppendRight) (v:Vect α n) (r:Vect α m) (i:Fin m) :
    (vecAppend v r).get ⟨n+i.val,(nLtIff _ _).mp (right n m i.val ((nLtIff _ _).mpr i.isLt))⟩=r.get i := by
  have hi:n+i.val<n+m:=(nLtIff _ _).mp (right n m i.val ((nLtIff _ _).mpr i.isLt))
  apply Option.some.inj
  rw [←vecOptChecked len (vecAppend v r) _ hi,←vecOptChecked len r i.val i.isLt]
  change (v.val++r.val).rotGetOpt (n+i.val)=r.val.rotGetOpt i.val
  exact (congrArg (v.val++r.val).rotGetOpt (congrArg (·+i.val) (vecLenValue len v).symm)).trans (rotGetAppendAt v.val r.val i.val)

theorem vecAppendListPA {α:Type u} {n m:Nat} (len:VecLenUnique) (outside:VecOutside) (left:VecAppendLeft) (right:VecAppendRight) (v:Vect α n) (r:Vect α m) :
    (vecAppend v r).toList=v.toList++r.toList := by
  apply rotExtOpt
  intro i
  change (vecAppend v r).val.rotGetOpt i=(v.val++r.val).rotGetOpt i
  by_cases h:i<n
  · have hi:i<n+m:=(nLtIff _ _).mp (left n m i ((nLtIff _ _).mpr h))
    rw [vecOptChecked len _ i hi,vecAppendGetLeft len left v r ⟨i,h⟩,←vecOptChecked len v i h]
    exact (rotGetAppendLeft v.val r.val i ((vecLenValue len v).symm ▸ h)).symm
  · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun e=>h ((nLtIff _ _).mp e)))
    let j:=i-n
    have ej:n+j=i:=addSub hn
    by_cases hj:j<m
    · have hi:n+j<n+m:=(nLtIff _ _).mp (right n m j ((nLtIff _ _).mpr hj))
      have e:v.val.length+j=i:=(congrArg (·+j) (vecLenValue len v)).trans ej
      calc
        _=(vecAppend v r).val.rotGetOpt (n+j) := congrArg (vecAppend v r).val.rotGetOpt ej.symm
        _=some ((vecAppend v r).get ⟨n+j,hi⟩) := vecOptChecked len _ _ hi
        _=some (r.get ⟨j,hj⟩) := congrArg some (vecAppendGetRight len right v r ⟨j,hj⟩)
        _=r.val.rotGetOpt j := (vecOptChecked len r j hj).symm
        _=(v.val++r.val).rotGetOpt (v.val.length+j) := (rotGetAppendAt _ _ _).symm
        _=(v.val++r.val).rotGetOpt i := congrArg (v.val++r.val).rotGetOpt e
    · have hm:m≤j:=(nLeIff _ _).mp (outside m j (fun e=>hj ((nLtIff _ _).mp e)))
      have hi:n+m≤i:=ej ▸ Nat.add_le_add_left hm n
      have h1:(vecAppend v r).val.length≤i:=(vecLenValue len _).symm ▸ hi
      exact (rotOptNone _ _ h1).trans (rotOptNone _ _ h1).symm

theorem vecDropIndex (n d i:Nat) (hi:i<n-d) : d+i<n := by
  have hd:d≤n:=by
    apply Nat.le_of_not_gt
    intro h
    have e:n-d=0:=subZero (Nat.le_of_lt h)
    exact Nat.not_lt_zero _ (e ▸ hi)
  exact (addSub hd) ▸ Nat.add_lt_add_left hi d

theorem vecDropGetValue {α:Type u} {n:Nat} (len:VecLenUnique) (right:VecAppendRight) (d:Nat) (v:Vect α n) (i:Fin (n-d)) :
    (vecDrop d v).get i=v.get ⟨d+i.val,vecDropIndex n d i.val i.isLt⟩ := by
  have hd:d≤n:=by
    apply Nat.le_of_not_gt
    intro h
    have e:n-d=0:=subZero (Nat.le_of_lt h)
    exact Nat.not_lt_zero i.val (e ▸ i.isLt)
  have h0:d+i.val<d+(n-d):=(nLtIff _ _).mp (right d (n-d) i.val ((nLtIff _ _).mpr i.isLt))
  have hi:d+i.val<n:=Eq.mp (congrArg (fun z => d+i.val<z) (addSub hd)) h0
  apply Option.some.inj
  rw [←vecOptChecked len (vecDrop d v) i.val i.isLt,←vecOptChecked len v (d+i.val) hi]
  exact rotGetDrop v.val d i.val

theorem vecDropListPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (right:VecAppendRight) (d:Nat) (v:Vect α n) :
    (vecDrop d v).toList=v.toList.drop d := by
  apply rotExtOpt
  intro i
  by_cases hi:i<n-d
  · change (vecDrop d v).val.rotGetOpt i=(v.val.drop d).rotGetOpt i
    rw [vecOptChecked len (vecDrop d v) i hi,vecDropGetValue len right d v ⟨i,hi⟩,←vecOptChecked len v (d+i) (vecDropIndex n d i hi),rotGetDrop]
  · have h:n-d≤i:=(nLeIff _ _).mp (outside _ _ (fun e=>hi ((nLtIff _ _).mp e)))
    have he:(vecDrop d v).val.length≤i:=(vecLenValue len _).symm ▸ h
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm

theorem vecTakeBound (n d i:Nat) (hi:i<min d n) : i<n ∧ i<d := by
  by_cases h:d≤n
  · have a:i<d:=(Nat.min_eq_left h) ▸ hi
    exact ⟨Nat.lt_of_lt_of_le a h,a⟩
  · have h':n≤d:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    have a:i<n:=(vecMinRight h') ▸ hi
    exact ⟨a,Nat.lt_of_lt_of_le a h'⟩

theorem vecTakeGetValue {α:Type u} {n:Nat} (len:VecLenUnique) (d:Nat) (v:Vect α n) (i:Fin (min d n)) :
    (vecTake d v).get i=v.get ⟨i.val,(vecTakeBound n d i.val i.isLt).1⟩ := by
  apply Option.some.inj
  rw [←vecOptChecked len (vecTake d v) i.val i.isLt,←vecOptChecked len v i.val (vecTakeBound n d i.val i.isLt).1]
  exact rotGetTake v.val d i.val (vecTakeBound n d i.val i.isLt).2

theorem vecTakeListPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (d:Nat) (v:Vect α n) :
    (vecTake d v).toList=v.toList.take d := by
  apply rotExtOpt
  intro i
  by_cases hi:i<min d n
  · change (vecTake d v).val.rotGetOpt i=(v.val.take d).rotGetOpt i
    rw [vecOptChecked len (vecTake d v) i hi,vecTakeGetValue len d v ⟨i,hi⟩,←vecOptChecked len v i (vecTakeBound n d i hi).1,rotGetTake v.val d i (vecTakeBound n d i hi).2]
  · have h:min d n≤i:=(nLeIff _ _).mp (outside _ _ (fun e=>hi ((nLtIff _ _).mp e)))
    have he:(vecTake d v).val.length≤i:=(vecLenValue len _).symm ▸ h
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm

theorem vecAppendNilValue {α:Type u} {n:Nat} (outside:VecOutside) (v:Vect α n) : vecAppend v List.Vector.nil=v :=
  vecToListInjective outside _ _ (rotAppendNil v.val)

theorem vecAppendConsZero {α:Type u} {n m:Nat} (len:VecLenUnique) (zero:VecZero) (left:VecAppendLeft) (a:α) (v:Vect α n) (r:Vect α m) :
    (vecAppend (List.Vector.cons a v) r).get ⟨0,(nLtIff _ _).mp (left (n+1) m 0 (zero n))⟩=a := by
  apply Option.some.inj
  rw [←vecOptChecked len]
  cases v;rfl

theorem vecAppendConsSucc {α:Type u} {n m:Nat} (len:VecLenUnique) (shift:VecShift) (a:α) (v:Vect α n) (r:Vect α m) (i:Fin (n+m)) (hi:i.val+1<(n+1)+m) :
    (vecAppend (List.Vector.cons a v) r).get ⟨i.val+1,hi⟩=(vecAppend v r).get i := by
  have h':i.val+1<(n+m)+1:=(nLtIff _ _).mp (shift (n+m) i.val ((nLtIff _ _).mpr i.isLt))
  have h2:i.val+1<(n+1)+m:=(Nat.succ_add n m).symm ▸ h'
  change (vecAppend (List.Vector.cons a v) r).get ⟨i.val+1,h2⟩=(vecAppend v r).get ⟨i.val,i.isLt⟩
  apply Option.some.inj
  rw [←vecOptChecked len,←vecOptChecked len]
  cases v
  rfl
end Peanlib.ScopeListSum
