namespace Peanlib.ScopeListSum
universe u v
def mapIdxScan {α:Type u} {β:Type v} (f:Nat→α→β) : Nat→List α→List β
  | _,[]=>[]
  | k,a::l=>f k a::mapIdxScan f (k+1) l
theorem mapIdxPushCF {α:Type u} (arr:Array α) (a:α) : (arr.push a).toList=arr.toList++[a] := by
  cases arr with
  | mk l=>
    change l.concat a=l++[a]
    induction l with
    | nil=>rfl
    | cons b l ih=>exact congrArg (List.cons b) ih
theorem mapIdxSizeCF {α:Type u} (arr:Array α) (a:α) : (arr.push a).size=arr.size+1 := by
  change (arr.push a).toList.length=arr.toList.length+1
  rw [mapIdxPushCF,rotAppendLen]
  rfl
theorem mapIdxScanLenCF {α:Type u} {β:Type v} (f:Nat→α→β) (l:List α) (k:Nat) : (mapIdxScan f k l).length=l.length := by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih (k+1))
theorem mapIdxGoPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:Nat→α→β) (n:Nat) :
    ∀ (l:List α) (arr:Array β),l.length<n→List.mapIdx.go f l arr=arr.toList++mapIdxScan f arr.size l := by
  induction n with
  | zero=>intro l arr h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l arr h
    cases l with
    | nil=>exact (rotAppendNil arr.toList).symm
    | cons a l=>
      have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
      change List.mapIdx.go f l (arr.push (f arr.size a))=arr.toList++(f arr.size a::mapIdxScan f (arr.size+1) l)
      rw [ih l _ hl,mapIdxPushCF,mapIdxSizeCF,rotAppendAssoc]
      rfl
theorem mapIdxEqScanPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:Nat→α→β) (l:List α) :
    List.mapIdx f l=mapIdxScan f 0 l:=mapIdxGoPA unshift f (l.length+1) l #[] (Nat.lt_succ_self _)
theorem mapIdxReadPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:Nat→α→β) (l:List α) (k i:Nat) (hi:i<l.length) :
    (mapIdxScan f k l).rotGetOpt i=some (f (k+i) (l.get ⟨i,hi⟩)) := by
  induction l generalizing k i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact congrArg some (congrArg (fun j=>f j a) (Nat.add_zero k).symm)
    | succ i=>
      have h:i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
      exact (ih (k+1) i h).trans (congrArg some (congrArg (fun j=>f j (l.get ⟨i,h⟩)) ((Nat.succ_add k i).trans (Nat.add_succ k i).symm)))
theorem mapIdxAppendOnePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:Nat→α→β) (l:List α) (a:α) :
    List.mapIdx f (l++[a])=List.mapIdx f l++[f l.length a] := by
  rw [mapIdxEqScanPA unshift f (l++[a]),mapIdxEqScanPA unshift f l]
  have hl:(mapIdxScan f 0 (l++[a])).length=l.length+1:=(mapIdxScanLenCF f _ _).trans (rotAppendLen l [a])
  have hr:(mapIdxScan f 0 l++[f l.length a]).length=l.length+1:=(rotAppendLen _ _).trans (congrArg (fun n=>n+1) (mapIdxScanLenCF f l 0))
  apply basicExtGetPA shift zero _ _ (hl.trans hr.symm)
  intro i hi hj
  have hib:i<(l++[a]).length:=mapIdxScanLenCF f (l++[a]) 0 ▸ hi
  apply Option.some.inj
  have hleft:=rotGetSome (mapIdxScan f 0 (l++[a])) i hi
  have hright:=rotGetSome (mapIdxScan f 0 l++[f l.length a]) i hj
  by_cases h:i<l.length
  · have hlen:i<(mapIdxScan f 0 l).length:=(mapIdxScanLenCF f l 0).symm ▸ h
    have e:(l++[a]).get ⟨i,hib⟩=l.get ⟨i,h⟩:=Option.some.inj ((rotGetSome (l++[a]) i hib).symm.trans ((rotGetAppendLeft l [a] i h).trans (rotGetSome l i h)))
    exact hleft.symm.trans ((mapIdxReadPA unshift f _ 0 i hib).trans ((congrArg (fun x=>some (f (0+i) x)) e).trans ((mapIdxReadPA unshift f l 0 i h).symm.trans ((rotGetAppendLeft _ _ i hlen).symm.trans hright))))
  · have he:i=l.length:=Nat.le_antisymm (Nat.le_of_lt_succ (Eq.mp (congrArg (fun n=>i<n) hl) hi)) (Nat.le_of_not_gt h)
    subst i
    have e0:(l++[a]).rotGetOpt l.length=some a:=rotGetAppendAt l [a] 0
    have e:(l++[a]).get ⟨l.length,hib⟩=a:=Option.some.inj ((rotGetSome _ _ hib).symm.trans e0)
    have er:(mapIdxScan f 0 l++[f l.length a]).rotGetOpt l.length=some (f l.length a):=
      (congrArg (mapIdxScan f 0 l++[f l.length a]).rotGetOpt (mapIdxScanLenCF f l 0).symm).trans (rotGetAppendAt _ _ 0)
    exact hleft.symm.trans ((mapIdxReadPA unshift f _ 0 l.length hib).trans ((congrArg (fun x=>some (f (0+l.length) x)) e).trans ((congrArg (fun k=>some (f k a)) (Nat.zero_add l.length)).trans (er.symm.trans hright))))
theorem mapIdxOfFnPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (f:Nat→α→β) :
    l.mapIdx f=List.ofFn (fun i:Fin l.length=>f i.val (l.get i)) := by
  rw [mapIdxEqScanPA unshift f l]
  have he:(mapIdxScan f 0 l).length=(List.ofFn (fun i:Fin l.length=>f i.val (l.get i))).length:=(mapIdxScanLenCF f l 0).trans (ofFnLenCF l.length _).symm
  apply basicExtGetPA shift zero _ _ he
  intro i hi hj
  have h:i<l.length:=mapIdxScanLenCF f l 0 ▸ hi
  apply Option.some.inj
  exact (rotGetSome _ i hi).symm.trans ((mapIdxReadPA unshift f l 0 i h).trans ((congrArg (fun k=>some (f k (l.get ⟨i,h⟩))) (Nat.zero_add i)).trans ((ofFnOptPA unshift l.length (fun i=>f i.val (l.get i)) i h).symm.trans (rotGetSome _ i hj))))
universe w
theorem mapIdxSeqRightCF {m:Type u→Type v} [Monad m] [LawfulMonad m] {α β:Type u} (x:m α) (y:m β) :
    x *> y=x >>= (fun _=>y) := by
  calc
    _ = Function.const α id <$> x <*> y := seqRight_eq x y
    _ = (x >>= fun _=>pure (id:β→β)) <*> y := congrArg (fun t=>t <*> y) (map_eq_pure_bind (Function.const α id) x)
    _ = (x >>= fun _=>pure (id:β→β)) >>= fun g=>g <$> y := seq_eq_bind_map _ _
    _ = x >>= (fun _=>pure (id:β→β) >>= fun g=>g <$> y) := LawfulMonad.bind_assoc _ _ _
    _ = x >>= (fun _=>id <$> y) := congrArg (fun t=>x >>= fun _=>t) (pure_bind (id:β→β) (fun g=>g <$> y))
    _ = x >>= (fun _=>y) := congrArg (fun t=>x >>= fun _=>t) (id_map y)
theorem mapIdxMAuxBoundPA {m:Type u→Type v} [Monad m] [LawfulMonad m] {α:Type w} (unshift:VecUnshift) (f:Nat→α→m PUnit) (n:Nat) :
    ∀ (l:List α) (arr:Array PUnit),l.length<n→List.mapIdxMAux' f arr.size l=List.mapIdxM.go f l arr *> pure PUnit.unit := by
  induction n with
  | zero=>intro l arr h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l arr h
    cases l with
    | nil=>
      change pure PUnit.unit=(pure arr.toList *> pure PUnit.unit)
      exact ((mapIdxSeqRightCF (pure arr.toList : m (List PUnit)) (pure PUnit.unit)).trans (pure_bind _ _)).symm
    | cons a l=>
      have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
      let x:=f arr.size a
      let next:=List.mapIdxM.go f l (arr.push PUnit.unit)
      let u:m PUnit:=pure PUnit.unit
      have hs:(arr.push PUnit.unit).size=arr.size+1:=mapIdxSizeCF arr _
      have ihEq:List.mapIdxMAux' f (arr.size+1) l=next *> u:=(congrArg (fun k=>List.mapIdxMAux' f k l) hs).symm.trans (ih l (arr.push PUnit.unit) hl)
      change x *> List.mapIdxMAux' f (arr.size+1) l = (x >>= fun (_:PUnit)=>next) *> u
      calc
        _ = x *> (next *> u) := congrArg (fun y=>x *> y) ihEq
        _ = x >>= (fun _=>next *> u) := mapIdxSeqRightCF _ _
        _ = x >>= (fun _=>next >>= fun _=>u) := congrArg (fun y=>x >>= fun _=>y) (mapIdxSeqRightCF _ _)
        _ = (x >>= fun _=>next) >>= fun _=>u := (LawfulMonad.bind_assoc x (fun _=>next) (fun _=>u)).symm
        _ = (x >>= fun _=>next) *> u := (mapIdxSeqRightCF _ _).symm
theorem mapIdxMAuxPA {m:Type u→Type v} [Monad m] [LawfulMonad m] {α:Type w} (unshift:VecUnshift) (f:Nat→α→m PUnit) (l:List α) (arr:Array PUnit) :
    List.mapIdxMAux' f arr.size l=List.mapIdxM.go f l arr *> pure PUnit.unit :=
  mapIdxMAuxBoundPA unshift f (l.length+1) l arr (Nat.lt_succ_self _)
end Peanlib.ScopeListSum
