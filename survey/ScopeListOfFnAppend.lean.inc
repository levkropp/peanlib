namespace Peanlib.ScopeListSum
universe u v
theorem ofFnSubBoundCF {m n i:Nat} (hm:m≤i) (hi:i<m+n) : i-m<n := by
  apply Nat.lt_of_not_ge
  intro h
  have e:=Nat.add_le_add_left h m
  rw [addSub hm] at e
  exact Nat.not_lt_of_ge e hi
def ofFnRightIndex {m n:Nat} (i:Fin (m+n)) (h:m≤i.val) : Fin n := ⟨i.val-m,ofFnSubBoundCF h i.isLt⟩
theorem ofFnLeftEqCF {m n:Nat} (i:Fin (m+n)) (h:i.val<m) : Fin.castAdd n (i.castLT h)=i := Fin.eq_of_val_eq rfl
theorem ofFnRightEqCF {m n:Nat} (i:Fin (m+n)) (h:m≤i.val) : Fin.natAdd m (ofFnRightIndex i h)=i := Fin.eq_of_val_eq (addSub h)
def ofFnAddCasesCF {m n:Nat} {motive:Fin (m+n)→Sort u}
    (left:∀ i,motive (Fin.castAdd n i)) (right:∀ i,motive (Fin.natAdd m i)) (i:Fin (m+n)) : motive i :=
  if h:i.val<m then (ofFnLeftEqCF i h) ▸ left (i.castLT h)
  else (ofFnRightEqCF i (Nat.le_of_not_lt h)) ▸ right (ofFnRightIndex i (Nat.le_of_not_lt h))
def ofFnFinAppendCF {m n:Nat} {α:Sort u} (f:Fin m→α) (g:Fin n→α) (i:Fin (m+n)) : α := @ofFnAddCasesCF m n (fun _=>α) f g i
theorem ofFnTransportConstCF {α:Sort u} {β:Sort v} {a b:α} (h:a=b) (x:β) : (@Eq.rec α a (fun _ _=>β) x b h)=x := by cases h;rfl
theorem ofFnAppendLeftCF {m n:Nat} {α:Type u} (f:Fin m→α) (g:Fin n→α) (i:Fin m) : ofFnFinAppendCF f g (Fin.castAdd n i)=f i := by
  unfold ofFnFinAppendCF ofFnAddCasesCF
  rw [dif_pos (show (Fin.castAdd n i).val<m from i.isLt)]
  rfl
theorem ofFnAppendRightCF {m n:Nat} {α:Type u} (f:Fin m→α) (g:Fin n→α) (i:Fin n) : ofFnFinAppendCF f g (Fin.natAdd m i)=g i := by
  have h:¬(Fin.natAdd m i).val<m:=Nat.not_lt_of_ge (Nat.le_add_right _ _)
  unfold ofFnFinAppendCF ofFnAddCasesCF
  rw [dif_neg h]
  apply (ofFnTransportConstCF _ _).trans
  exact congrArg g (Fin.eq_of_val_eq (undo m i.val))
theorem ofFnAppendSplitPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (m n:Nat) (f:Fin (m+n)→α) :
    List.ofFn f=List.ofFn (fun i:Fin m=>f (Fin.castAdd n i))++List.ofFn (fun j:Fin n=>f (Fin.natAdd m j)) := by
  let l:=List.ofFn (fun i:Fin m=>f (Fin.castAdd n i))
  let r:=List.ofFn (fun j:Fin n=>f (Fin.natAdd m j))
  have hl:l.length=m:=ofFnLenCF _ _
  have hr:r.length=n:=ofFnLenCF _ _
  apply basicExtGetPA shift zero _ _ ((ofFnLenCF (m+n) f).trans ((rotAppendLen l r).trans (congrArg₂ Nat.add hl hr)).symm)
  intro i hi hj
  have hmn:i<m+n:=ofFnLenCF _ f ▸ hi
  apply Option.some.inj
  rw [←rotGetSome,←rotGetSome]
  by_cases h:i<m
  · have h1:i<l.length:=hl.symm ▸ h
    rw [ofFnOptPA unshift (m+n) f i hmn,rotGetAppendLeft l r i h1]
    exact (ofFnOptPA unshift m (fun k:Fin m=>f (Fin.castAdd n k)) i h).symm
  · have hg:m≤i:=Nat.le_of_not_gt h
    obtain ⟨j,ej⟩:=Nat.le.dest hg
    have h0:j<n:=Nat.lt_of_add_lt_add_left (ej.symm ▸ hmn)
    have ei:l.length+j=i:=(congrArg (fun z=>z+j) hl).trans ej
    rw [ofFnOptPA unshift _ _ i hmn]
    calc
      some (f ⟨i,hmn⟩)=some (f (Fin.natAdd m ⟨j,h0⟩)) := congrArg (fun z=>some (f z)) (Fin.eq_of_val_eq ej.symm)
      _ = r.rotGetOpt j := (ofFnOptPA unshift n (fun j:Fin n=>f (Fin.natAdd m j)) j h0).symm
      _ = (l++r).rotGetOpt (l.length+j) := (rotGetAppendAt l r j).symm
      _ = (l++r).rotGetOpt i := congrArg (List.rotGetOpt (l++r)) ei
theorem ofFnFinAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {m n:Nat} (f:Fin m→α) (g:Fin n→α) :
    List.ofFn (ofFnFinAppendCF f g)=List.ofFn f++List.ofFn g := by
  rw [ofFnAppendSplitPA shift unshift zero]
  exact congrArg₂ List.append (ofFnPointwisePA shift unshift zero m _ _ (ofFnAppendLeftCF f g)) (ofFnPointwisePA shift unshift zero n _ _ (ofFnAppendRightCF f g))
theorem ofFnConcatCF {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by
  induction l with | nil=>rfl | cons b l ih=>exact congrArg (List.cons b) ih
theorem ofFnSnocPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {n:Nat} (f:Fin (n+1)→α) :
    List.ofFn f=(List.ofFn fun i:Fin n=>f i.castSucc).concat (f (Fin.last n)) := by
  rw [ofFnConcatCF,ofFnAppendSplitPA shift unshift zero n 1 f]
  rfl
end Peanlib.ScopeListSum
