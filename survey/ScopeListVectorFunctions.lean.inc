namespace Peanlib.ScopeListSum
universe u v w

def vecOfFn {α:Type u} : ∀ {n:Nat}, (Fin n→α)→Vect α n
  | 0,_=>List.Vector.nil
  | n+1,f=>List.Vector.cons (f (vecZeroIdx n)) (vecOfFn (fun i=>f i.succ))

theorem vecFoldLoopSucc {α:Type u} {n:Nat} (f:Fin (n+1)→α→α) (i:Nat) (hi:i+1≤n+1) (x:α) :
    Fin.foldr.loop (n+1) f (i+1) hi x=f (vecZeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x) := by
  induction i generalizing x with
  | zero=>rfl
  | succ i ih=>
    exact ih (Nat.le_of_lt hi) (f ⟨i+1,hi⟩ x)

theorem vecOfFnList {α:Type u} (n:Nat) (f:Fin n→α) : (vecOfFn f).toList=List.ofFn f := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have h:List.ofFn f=f (vecZeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) :=
      vecFoldLoopSucc (fun i x=>f i::x) n (Nat.le_refl _) []
    change (List.Vector.cons (f (vecZeroIdx n)) (vecOfFn (fun i:Fin n=>f i.succ))).val=List.ofFn f
    rw [vecConsValue,h]
    exact congrArg (List.cons (f (vecZeroIdx n))) (ih (fun i=>f i.succ))

theorem vecOfFnGetValue {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) (i:Fin n) : (vecOfFn f).get i=f i := by
  induction n with
  | zero=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n ih=>
    obtain ⟨j,jh⟩:=i
    cases j with
    | zero=>
      exact vecConsHeadValue zero (f (vecZeroIdx n)) (vecOfFn (fun i:Fin n=>f i.succ))
    | succ j=>
      have hj:j<n:=(nLtIff _ _).mp (unshift n j ((nLtIff _ _).mpr jh))
      let k:Fin n:=⟨j,hj⟩
      change (List.Vector.cons (f (vecZeroIdx n)) (vecOfFn (fun i:Fin n=>f i.succ))).get k.succ=f k.succ
      exact (vecConsSuccValue shift _ _ k).trans (ih (fun i=>f i.succ) k)

theorem vecOfFnInverse {α:Type u} {n:Nat} (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (v:Vect α n) :
    vecOfFn (fun i=>v.get i)=v :=
  vecExt outside _ _ (vecOfFnGetValue shift unshift zero n (fun i=>v.get i))

theorem vecOfFnTail {α:Type u} {n:Nat} (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:Fin (n+1)→α) :
    (vecOfFn f).tail=vecOfFn (fun i:Fin n=>f i.succ) := by
  apply vecExt outside
  intro i
  exact (vecTailGetValue shift (vecOfFn f) i).trans ((vecOfFnGetValue shift unshift zero (n+1) f i.succ).trans (vecOfFnGetValue shift unshift zero n (fun i=>f i.succ) i).symm)

theorem vecOfFnHead {α:Type u} {n:Nat} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:Fin (n+1)→α) :
    (vecOfFn f).head=f (vecZeroIdx n) :=
  (vecHeadValue zero _).symm.trans (vecOfFnGetValue shift unshift zero _ _ _)

theorem vecTailListValue {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (v:Vect α n) :
    v.tail.toList=v.toList.tail := by
  apply rotExtOpt
  intro i
  cases n with
  | zero=>
    have h:=vecEmptyValue outside v
    rw [h,vecEmptyValue outside v.tail]
    cases i <;> rfl
  | succ n=>
    by_cases hi:i<n
    · have hi':i+1<n+1:=(nLtIff _ _).mp (shift n i ((nLtIff _ _).mpr hi))
      change v.tail.val.rotGetOpt i=v.val.tail.rotGetOpt i
      rw [vecOptChecked len v.tail i hi]
      have he: v.get ⟨i+1,hi'⟩=v.tail.get ⟨i,hi⟩:=(vecTailGetValue shift v ⟨i,hi⟩).symm
      rw [←he,←vecOptChecked len v (i+1) hi']
      cases v with
      | mk l h=>cases l with | nil=>exact False.elim (Nat.noConfusion h) | cons a l=>rfl
    · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun p=>hi ((nLtIff _ _).mp p)))
      have h1:v.tail.val.length≤i:=(vecLenValue len v.tail).symm ▸ hn
      have h2:v.toList.tail.length≤i:=by
        cases v with
        | mk l h=>cases l with | nil=>exact False.elim (Nat.noConfusion h) | cons a l=>exact (Nat.succ.inj h).symm ▸ hn
      exact (rotOptNone _ _ h1).trans (rotOptNone _ _ h2).symm

def vecReverse {α:Type u} {n:Nat} (v:Vect α n) : Vect α n := ⟨v.toList.reverse,(rotRevLen _).trans v.property⟩

theorem vecReverseInv {α:Type u} {n:Nat} (outside:VecOutside) (v:Vect α n) : vecReverse (vecReverse v)=v := by
  apply vecExt outside
  intro i
  exact vecGetTransport _ _ (rotRevInv v.val) i

theorem vecReverseHead {α:Type u} {n:Nat} (len:VecLenUnique) (zero:VecZero) (comp:VecComplement) (v:Vect α (n+1)) :
    (vecReverse v).head=v.last := by
  rw [←vecHeadValue zero]
  have eq:0+n+1=v.val.length:=(congrArg Nat.succ (Nat.zero_add n)).trans (vecLenValue len v).symm
  have hn:n<n+1:=(nLtIff _ _).mp (comp (n+1) 0 n (congrArg Nat.succ (Nat.zero_add n)))
  change (vecReverse v).get ⟨0,(nLtIff _ _).mp (zero n)⟩=v.get ⟨n,hn⟩
  apply Option.some.inj
  rw [←vecOptChecked len (vecReverse v) 0 ((nLtIff _ _).mp (zero n))]
  change v.val.reverse.rotGetOpt 0=some (v.get ⟨n,hn⟩)
  rw [rotRevGet v.val 0 n eq,vecOptChecked len v n hn]

theorem vecMapTwoNil {α:Type u} {β:Type v} {γ:Type w} (outside:VecOutside) (f:α→β→γ) : vecMapTwo f List.Vector.nil List.Vector.nil=List.Vector.nil :=
  vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))

theorem vecMapTwoCons {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (v:Vect α n) (b:β) (r:Vect β n) (f:α→β→γ) :
    vecMapTwo f (List.Vector.cons a v) (List.Vector.cons b r)=List.Vector.cons (f a b) (vecMapTwo f v r) := by
  apply vecExt outside
  intro i
  obtain ⟨j,jh⟩:=i
  cases j with
  | zero=>
    rw [vecMapTwoGet len]
    exact (congrArg (fun x=>f x ((List.Vector.cons b r).get (vecZeroIdx n))) (vecConsHeadValue zero a v)).trans ((congrArg (f a) (vecConsHeadValue zero b r)).trans (vecConsHeadValue zero (f a b) (vecMapTwo f v r)).symm)
  | succ j=>
    let k:Fin n:=⟨j,(nLtIff _ _).mp (unshift n j ((nLtIff _ _).mpr jh))⟩
    change (vecMapTwo f (List.Vector.cons a v) (List.Vector.cons b r)).get k.succ=(List.Vector.cons (f a b) (vecMapTwo f v r)).get k.succ
    rw [vecMapTwoGet len,vecConsSuccValue shift a v,vecConsSuccValue shift b r,vecConsSuccValue shift (f a b),vecMapTwoGet len]

theorem vecRepSucc {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) :
    vecReplicate (n+1) a=List.Vector.cons a (vecReplicate n a) := by
  apply vecExt outside
  intro i
  obtain ⟨j,jh⟩:=i
  cases j with
  | zero=>exact (vecRepGet len a (vecZeroIdx n)).trans (vecConsHeadValue zero a (vecReplicate n a)).symm
  | succ j=>
    let k:Fin n:=⟨j,(nLtIff _ _).mp (unshift n j ((nLtIff _ _).mpr jh))⟩
    exact (vecRepGet len a k.succ).trans ((vecConsSuccValue shift a (vecReplicate n a) k).trans (vecRepGet len a k)).symm
theorem vecListOfFnGet {α:Type u} (unshift:VecUnshift) (n:Nat) (f:Fin n→α) (i:Nat) (hi:i<n) :
    (List.ofFn f).rotGetOpt i=some (f ⟨i,hi⟩) := by
  induction n generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    have h:List.ofFn f=f (vecZeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) := vecFoldLoopSucc (fun i x=>f i::x) n (Nat.le_refl _) []
    rw [h]
    cases i with
    | zero=>rfl
    | succ i=>
      have hj:i<n:=(nLtIff _ _).mp (unshift n i ((nLtIff _ _).mpr hi))
      exact ih (fun j=>f j.succ) i hj

theorem vecOfFnListPA {α:Type u} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) :
    (vecOfFn f).toList=List.ofFn f := by
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · change (vecOfFn f).val.rotGetOpt i=(List.ofFn f).rotGetOpt i
    rw [vecOptChecked len _ i hi,vecOfFnGetValue shift unshift zero,vecListOfFnGet unshift n f i hi]
  · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun h=>hi ((nLtIff _ _).mp h)))
    have h1:(vecOfFn f).val.length≤i:=(vecLenValue len _).symm ▸ hn
    have h2:(List.ofFn f).length≤i:=(congrArg List.length (vecOfFnList n f)) ▸ h1
    exact (rotOptNone _ _ h1).trans (rotOptNone _ _ h2).symm

theorem vecLastDefPA {α:Type u} {n:Nat} (len:VecLenUnique) (comp:VecComplement) (v:Vect α (n+1)) :
    v.last=v.get (Fin.last n) := by
  have hn:n<n+1:=(nLtIff _ _).mp (comp (n+1) 0 n (congrArg Nat.succ (Nat.zero_add n)))
  change v.get ⟨n,hn⟩=v.get ⟨n,hn⟩
  apply Option.some.inj
  exact (vecOptChecked len v n hn).symm.trans (vecOptChecked len v n hn)

theorem vecReverseListPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (comp:VecComplement) (v:Vect α n) :
    (vecReverse v).toList=v.toList.reverse := by
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · let j:=n-(i+1)
    have e:i+j+1=n:=rotCompWitness i n hi
    have hj:j<n:=(nLtIff _ _).mp (comp n i j e)
    have e':i+j+1=v.val.length:=e.trans (vecLenValue len v).symm
    have h1:(vecReverse v).val.rotGetOpt i=v.val.rotGetOpt j:=rotRevGet v.val i j e'
    have h2:=vecOptChecked len v j hj
    change (vecReverse v).val.rotGetOpt i=v.val.reverse.rotGetOpt i
    exact (h1.trans h2).trans ((rotRevGet v.val i j e').trans h2).symm
  · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun h=>hi ((nLtIff _ _).mp h)))
    have h1:(vecReverse v).val.length≤i:=(vecLenValue len _).symm ▸ hn
    have h2:v.val.reverse.length≤i:=((rotRevLen v.val).trans (vecLenValue len v)).symm ▸ hn
    exact (rotOptNone _ _ h1).trans (rotOptNone _ _ h2).symm
end Peanlib.ScopeListSum
