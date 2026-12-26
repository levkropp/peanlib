namespace Peanlib.ScopeListSum
universe u
theorem ofFnRowBoundCF {m n:Nat} (i:Fin m) (j:Fin n) : i.val*n+j.val<m*n := by
  calc
    i.val*n+j.val<i.val*n+n:=Nat.add_lt_add_left j.isLt _
    _=(i.val+1)*n:=(Nat.succ_mul i.val n).symm
    _≤m*n:=Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
def ofFnRowIndex {m n:Nat} (i:Fin m) (j:Fin n) : Fin (m*n) := ⟨i.val*n+j.val,ofFnRowBoundCF i j⟩
def ofFnRowIndexComm {m n:Nat} (i:Fin n) (j:Fin m) : Fin (m*n) :=
  ⟨m*i.val+j.val, by
    have h:=ofFnRowBoundCF i j
    rw [Nat.mul_comm i.val m,Nat.mul_comm n m] at h
    exact h⟩
theorem ofFnCastCF {α:Type u} {m n:Nat} (e:m=n) (f:Fin m→α) :
    List.ofFn f=List.ofFn (fun i:Fin n=>f (Fin.cast e.symm i)) := by cases e;rfl
theorem ofFnFlattenAppendCF {α:Type u} (l r:List (List α)) : (l++r).flatten=l.flatten++r.flatten := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change a++(l++r).flatten=(a++l.flatten)++r.flatten;rw [ih,rotAppendAssoc]
theorem ofFnProductPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (m n:Nat) (f:Fin (m*n)→α) :
    List.ofFn f=(List.ofFn fun i:Fin m=>List.ofFn fun j:Fin n=>f (ofFnRowIndex i j)).flatten := by
  induction m with
  | zero=>
    rw [ofFnCastCF (Nat.zero_mul n) f]
    rfl
  | succ m ih=>
    let g:Fin (m*n+n)→α:=fun k=>f (Fin.cast (Nat.succ_mul m n).symm k)
    have e:List.ofFn f=List.ofFn g:=ofFnCastCF (Nat.succ_mul m n) f
    rw [e,ofFnAppendSplitPA shift unshift zero (m*n) n g,ofFnSnocPA shift unshift zero,ofFnConcatCF,ofFnFlattenAppendCF]
    change List.ofFn (fun i:Fin (m*n)=>g (Fin.castAdd n i))++List.ofFn (fun j:Fin n=>g (Fin.natAdd (m*n) j)) =
       (List.ofFn fun i:Fin m=>List.ofFn fun j:Fin n=>f (ofFnRowIndex i.castSucc j)).flatten ++ (List.ofFn (fun j:Fin n=>f (ofFnRowIndex (Fin.last m) j)) ++ [])
    rw [rotAppendNil]
    rw [ih (fun i:Fin (m*n)=>g (Fin.castAdd n i))]
    apply congrArg₂ List.append
    · apply congrArg List.flatten
      apply ofFnPointwisePA shift unshift zero
      intro i
      apply ofFnPointwisePA shift unshift zero
      intro j
      exact congrArg f (Fin.eq_of_val_eq rfl)
    · apply ofFnPointwisePA shift unshift zero
      intro j
      exact congrArg f (Fin.eq_of_val_eq rfl)
theorem ofFnProductCommPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (m n:Nat) (f:Fin (m*n)→α) :
    List.ofFn f=(List.ofFn fun i:Fin n=>List.ofFn fun j:Fin m=>f (ofFnRowIndexComm i j)).flatten := by
  rw [ofFnCastCF (Nat.mul_comm m n) f,ofFnProductPA shift unshift zero n m]
  apply congrArg List.flatten
  apply ofFnPointwisePA shift unshift zero
  intro i
  apply ofFnPointwisePA shift unshift zero
  intro j
  exact congrArg f (Fin.eq_of_val_eq (congrArg (fun k=>k+j.val) (Nat.mul_comm i.val m)))
theorem ofFnModPosCF {m n:Nat} (i:Fin (m*n)) : 0<n :=
  Nat.pos_of_ne_zero (fun e=>Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt ((congrArg (Nat.mul m) e).trans rfl)))
def ofFnRepeatCF {n:Nat} {α:Sort u} (m:Nat) (a:Fin n→α) (i:Fin (m*n)) : α := a ⟨i.val%n,Nat.mod_lt _ (ofFnModPosCF i)⟩
theorem ofFnSplitFuel (m : Nat) (hm : 0<m) (fuel n : Nat) (hn : n<fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h : m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_ * _),Nat.add_assoc]
      exact (congrArg (fun r => m+r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]; exact Nat.zero_add _

theorem ofFnSplitCore {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact ofFnSplitFuel m hm _ n _

theorem ofFnRemSmall {m n : Nat} (h : n<m) : Nat.modCore n m=n := by
  have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]

theorem ofFnSplitNat {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (ofFnRemSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h : m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (ofFnRemSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m*(n/m)+r) e).trans (ofFnSplitCore hm n)

theorem ofFnModMulAddCF (m k j:Nat) (h:j<m) : (k*m+j)%m=j := by
  let x:=k*m+j
  let q:=x/m
  let r:=x%m
  have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le j) h
  have hr:r<m:=Nat.mod_lt x hm
  have e:m*q+r=m*k+j:=(ofFnSplitNat hm x).trans (congrArg (fun v=>v+j) (Nat.mul_comm k m))
  have hq:q=k:=Nat.le_antisymm (Nat.le_of_not_gt (fun hlt=>by
    have h1:m*(k+1)≤m*q:=Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
    have h2:m*q≤m*k+j:=Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)
    have h3:m*k+j<m*(k+1):=(Nat.add_lt_add_left h _).trans_eq (Nat.mul_succ m k).symm
    exact Nat.not_lt_of_ge (Nat.le_trans h1 h2) h3))
    (Nat.le_of_not_gt (fun hlt=>by
      have h1:m*(q+1)≤m*k:=Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
      have h2:m*k≤m*q+r:=Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm)
      have h3:m*q+r<m*(q+1):=(Nat.add_lt_add_left hr _).trans_eq (Nat.mul_succ m q).symm
      exact Nat.not_lt_of_ge (Nat.le_trans h1 h2) h3))
  rw [hq] at e
  exact (undo (m*k) r).symm.trans ((congrArg (fun z=>z-m*k) e).trans (undo (m*k) j))
theorem ofFnRepeatPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {m:Nat} (a:Fin m→α) (n:Nat) :
    List.ofFn (ofFnRepeatCF n a)=(List.replicate n (List.ofFn a)).flatten := by
  rw [ofFnProductPA shift unshift zero n m,←ofFnConstPA shift unshift zero n (List.ofFn a)]
  apply congrArg List.flatten
  apply ofFnPointwisePA shift unshift zero
  intro i
  apply ofFnPointwisePA shift unshift zero
  intro j
  exact congrArg a (Fin.eq_of_val_eq (ofFnModMulAddCF m i.val j.val j.isLt))
end Peanlib.ScopeListSum
