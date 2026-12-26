namespace Peanlib.ScopeListSum
universe u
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
theorem periodShiftBoundPA (shift:VecShift) (unshift:VecUnshift) (_zero:VecZero) (i p n:Nat) :
    i<n-p ↔ i+p<n := by
  induction p generalizing n with
  | zero=>rfl
  | succ p ih=>
    cases n with
    | zero=>
      constructor
      · intro h
        rw [Nat.zero_sub] at h
        exact False.elim (Nat.not_lt_zero _ h)
      · intro h;exact False.elim (Nat.not_lt_zero _ h)
    | succ n=>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
      exact ⟨fun h=>(nLtIff _ _).mp (shift n (i+p) ((nLtIff _ _).mpr ((ih n).mp h))),fun h=>(ih n).mpr ((nLtIff _ _).mp (unshift n (i+p) ((nLtIff _ _).mpr h)))⟩
theorem periodPrefixReadPA {α:Type u} (shift:VecShift) (_unshift:VecUnshift) (zero:VecZero) (l r:List α) :
    l.IsPrefix r ↔ (∀ i, i<l.length → l.rotGetOpt i=r.rotGetOpt i) := by
  constructor
  · intro h i hi
    obtain ⟨t,e⟩:=h
    rw [←e,rotGetAppendLeft l t i hi]
  · induction l generalizing r with
    | nil=>intro _;exact ⟨r,rfl⟩
    | cons a l ih=>
      intro h
      have h0:=h 0 ((nLtIff _ _).mp (zero l.length))
      cases r with
      | nil=>nomatch h0
      | cons b r=>
        have e:a=b:=Option.some.inj h0
        subst b
        obtain ⟨t,e⟩:=ih r (fun i hi=>h (i+1) ((nLtIff _ _).mp (shift l.length i ((nLtIff _ _).mpr hi))))
        exact ⟨t,congrArg (List.cons a) e⟩
theorem periodPrefixCancelCF {α:Type u} (s l r:List α) : (s++l).IsPrefix (s++r)↔l.IsPrefix r := by
  constructor
  · intro h
    obtain ⟨t,e⟩:=h
    refine ⟨t,?_⟩
    rw [rotAppendAssoc] at e
    induction s with
    | nil=>exact e
    | cons a s ih=>exact ih (List.cons.inj e).2
  · intro h
    obtain ⟨t,e⟩:=h
    exact ⟨t,(rotAppendAssoc s l t).trans (congrArg (fun x=>s++x) e)⟩
theorem periodDropPrefixCF {α:Type u} (w:List α) (p:Nat) : w.HasPeriod p↔(w.drop p).IsPrefix w := by
  unfold List.HasPeriod
  have h:=periodPrefixCancelCF (w.take p) (w.drop p) w
  rw [List.take_append_drop] at h
  exact h
theorem periodDropReadCF {α:Type u} (w:List α) (p i:Nat) : (w.drop p).rotGetOpt i=w.rotGetOpt (p+i) := by
  induction p generalizing w with
  | zero=>exact congrArg w.rotGetOpt (Nat.zero_add i).symm
  | succ p ih=>
    cases w with
    | nil=>cases i <;> rfl
    | cons a w=>
      rw [Nat.succ_add]
      exact ih w
theorem periodIndexPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p:Nat) :
    w.HasPeriod p↔∀ i, i+p<w.length→w.rotGetOpt i=w.rotGetOpt (i+p) := by
  constructor
  · intro h i hi
    have q:=(periodPrefixReadPA shift unshift zero _ _).mp ((periodDropPrefixCF w p).mp h)
    have hb:i<(w.drop p).length:=by rw [List.length_drop];exact (periodShiftBoundPA shift unshift zero i p w.length).mpr hi
    exact (q i hb).symm.trans ((periodDropReadCF w p i).trans (congrArg w.rotGetOpt (Nat.add_comm p i)))
  · intro h
    apply (periodDropPrefixCF w p).mpr
    apply (periodPrefixReadPA shift unshift zero _ _).mpr
    intro i hi
    have hb:i+p<w.length:=(periodShiftBoundPA shift unshift zero i p w.length).mp (by rw [← List.length_drop];exact hi)
    exact ((periodDropReadCF w p i).trans (congrArg w.rotGetOpt (Nat.add_comm p i))).trans (h i hb).symm
theorem periodIndexSubPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p:Nat) :
    w.HasPeriod p↔∀ i, i<w.length-p→w.rotGetOpt i=w.rotGetOpt (i+p) := by
  have e:=periodIndexPA shift unshift zero w p
  exact ⟨fun h i hi=>e.mp h i ((periodShiftBoundPA shift unshift zero i p _).mp hi),fun h=>e.mpr (fun i hi=>h i ((periodShiftBoundPA shift unshift zero i p _).mpr hi))⟩
theorem periodLargePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p:Nat) (h:w.length≤p) :
    w.HasPeriod p := by
  apply (periodIndexPA shift unshift zero w p).mpr
  intro i hi
  exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h (Nat.le_add_left p i)) hi)
theorem periodFactorPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l w r:List α) (p:Nat)
    (h:(l++w++r).HasPeriod p) : w.HasPeriod p := by
  apply (periodIndexPA shift unshift zero w p).mpr
  intro i hi
  have hi0:i<w.length:=Nat.lt_of_le_of_lt (Nat.le_add_right i p) hi
  rw [rotAppendAssoc] at h
  have hread:∀ j, j<w.length→(l++(w++r)).rotGetOpt (l.length+j)=w.rotGetOpt j:=fun j hj=>(rotGetAppendAt l (w++r) j).trans (rotGetAppendLeft w r j hj)
  have hh:l.length+i+p<(l++(w++r)).length:=by
    rw [rotAppendLen,rotAppendLen,Nat.add_assoc]
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi (Nat.le_add_right w.length r.length)) _
  have e:=(periodIndexPA shift unshift zero _ p).mp h (l.length+i) hh
  rw [Nat.add_assoc,hread i hi0,hread (i+p) hi] at e
  exact e
theorem periodDropAddPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (q k:Nat)
    (h:w.HasPeriod q) (g:w.HasPeriod (k+q)) : (w.drop q).HasPeriod k := by
  apply (periodIndexPA shift unshift zero _ k).mpr
  intro i hi
  have hbound:i+k+q<w.length:=(periodShiftBoundPA shift unshift zero (i+k) q _).mp (by rw [← List.length_drop];exact hi)
  have e1:i+q<w.length:=Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right i k) q) hbound
  have e2:i+(k+q)<w.length:=Nat.add_assoc i k q ▸ hbound
  rw [periodDropReadCF,periodDropReadCF,Nat.add_comm q i,Nat.add_comm q (i+k)]
  exact ((periodIndexPA shift unshift zero w q).mp h i e1).symm.trans (((periodIndexPA shift unshift zero w (k+q)).mp g i e2).trans (congrArg w.rotGetOpt (Nat.add_assoc i k q).symm))

theorem periodModZeroCF (i:Nat) : i % 0=i := by
  cases i with
  | zero=>rfl
  | succ i=>
    change (if 0≤i+1 then Nat.modCore (i+1) 0 else i+1)=i+1
    rw [if_pos (Nat.zero_le _),Nat.modCore,dif_neg (Nat.lt_irrefl 0)]
theorem periodAddMulCF (a b p:Nat) : (a+b)*p=a*p+b*p := by
  induction b with
  | zero=>exact (congrArg (fun x=>x*p) (Nat.add_zero a)).trans ((congrArg (fun x=>a*p+x) (Nat.zero_mul p)).trans (Nat.add_zero _)).symm
  | succ b ih=>rw [Nat.add_succ,Nat.succ_mul,ih,Nat.succ_mul,Nat.add_assoc]
theorem periodModShiftCF (p i k:Nat) (hp:0<p) : (i+k*p)%p=i%p := by
  have h:=ofFnSplitNat hp i
  have e:i+k*p=(i/p+k)*p+i%p:=by
    rw [periodAddMulCF,Nat.mul_comm (i/p) p]
    have q:=h.symm
    calc
      i+k*p=(p*(i/p)+i%p)+k*p:=congrArg (fun z=>z+k*p) q
      _=p*(i/p)+k*p+i%p:=by rw [Nat.add_assoc,Nat.add_comm (i%p),←Nat.add_assoc]
  exact (congrArg (fun x=>x%p) e).trans (ofFnModMulAddCF p (i/p+k) (i%p) (Nat.mod_lt _ hp))
theorem periodRepeatReadPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p:Nat) (h:w.HasPeriod p) (k j:Nat) :
    k*p+j<w.length → w.rotGetOpt j=w.rotGetOpt (k*p+j) := by
  induction k with
  | zero=>intro _;rw [Nat.zero_mul,Nat.zero_add]
  | succ k ih=>
    intro hi
    have e:(k+1)*p+j=k*p+j+p:=by rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm p j,←Nat.add_assoc]
    rw [e] at hi ⊢
    exact (ih (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi)).trans ((periodIndexPA shift unshift zero w p).mp h (k*p+j) hi)
theorem periodModReadPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p i:Nat) (h:w.HasPeriod p) (hi:i<w.length) :
    w.rotGetOpt (i%p)=w.rotGetOpt i := by
  cases p with
  | zero=>rw [periodModZeroCF]
  | succ p=>
    have e:(i/(p+1))*(p+1)+i%(p+1)=i:=(congrArg (fun x=>x+i%(p+1)) (Nat.mul_comm _ _)).trans (ofFnSplitNat (Nat.succ_pos p) i)
    have ht:=periodRepeatReadPA shift unshift zero w (p+1) h (i/(p+1)) (i%(p+1)) (e.symm ▸ hi)
    exact ht.trans (congrArg w.rotGetOpt e)
theorem periodModIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p:Nat) :
    w.HasPeriod p↔∀ i,i<w.length→w.rotGetOpt i=w.rotGetOpt (i%p) := by
  constructor
  · intro h i hi;exact (periodModReadPA shift unshift zero w p i h hi).symm
  · intro h
    apply (periodIndexPA shift unshift zero w p).mpr
    intro i hi
    cases p with
    | zero=>rfl
    | succ p=>
      have e:(i+(p+1))%(p+1)=i%(p+1):=by
        have ht:=periodModShiftCF (p+1) i 1 (Nat.succ_pos p)
        rw [Nat.one_mul] at ht
        exact ht
      exact (h i (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi)).trans ((congrArg w.rotGetOpt e.symm).trans (h (i+(p+1)) hi).symm)

theorem periodTakeLenCF {α:Type u} (w:List α) (n:Nat) (h:n≤w.length) : (w.take n).length=n := by
  induction n generalizing w with
  | zero=>rfl
  | succ n ih=>
    cases w with
    | nil=>exact False.elim (Nat.not_succ_le_zero _ h)
    | cons a w=>exact congrArg Nat.succ (ih w (Nat.le_of_succ_le_succ h))
theorem periodTakeReadPA {α:Type u} (_shift:VecShift) (unshift:VecUnshift) (_zero:VecZero) (w:List α) (n i:Nat) (hn:n≤w.length) (hi:i<n) :
    (w.take n).rotGetOpt i=w.rotGetOpt i := by
  induction n generalizing w i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    cases w with
    | nil=>exact False.elim (Nat.not_succ_le_zero _ hn)
    | cons a w=>
      cases i with
      | zero=>rfl
      | succ i=>exact ih w i (Nat.le_of_succ_le_succ hn) ((nLtIff _ _).mp (unshift n i ((nLtIff _ _).mpr hi)))
theorem periodExtendReadPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p n:Nat) (hp:0<p) (hd:p∣n) (hn:n≤w.length) (h:w.HasPeriod p) :
    ∀ j,j<(w.take n++w).length→(w.take n++w).rotGetOpt j=w.rotGetOpt (j%p) := by
  intro j hj
  rw [rotAppendLen,periodTakeLenCF w n hn] at hj
  by_cases hsmall:j<n
  · have ht:j<(w.take n).length:=(periodTakeLenCF w n hn).symm ▸ hsmall
    exact (rotGetAppendLeft _ _ j ht).trans ((periodTakeReadPA shift unshift zero w n j hn hsmall).trans ((periodModReadPA shift unshift zero w p j h (Nat.lt_of_lt_of_le hsmall hn)).symm))
  · have hjn:n≤j:=Nat.le_of_not_gt hsmall
    have e:n+(j-n)=j:=addSub hjn
    have ht:j-n<w.length:=by
      apply Nat.lt_of_not_ge
      intro bad
      have hb:n+w.length≤n+(j-n):=Nat.add_le_add_left bad n
      exact Nat.not_lt_of_ge (e ▸ hb) hj
    have er:(w.take n).length+(j-n)=j:=(congrArg (fun x=>x+(j-n)) (periodTakeLenCF w n hn)).trans e
    obtain ⟨k,hk⟩:=hd
    have e2:j=(j-n)+k*p:=e.symm.trans ((congrArg (fun x=>x+(j-n)) hk).trans ((Nat.add_comm _ _).trans (congrArg (fun x=>(j-n)+x) (Nat.mul_comm p k))))
    have em:j%p=(j-n)%p:=(congrArg (fun x=>x%p) e2).trans (periodModShiftCF p (j-n) k hp)
    have hr:(w.take n++w).rotGetOpt j=w.rotGetOpt (j-n):=(congrArg (w.take n++w).rotGetOpt er.symm).trans (rotGetAppendAt (w.take n) w (j-n))
    exact hr.trans ((periodModReadPA shift unshift zero w p (j-n) h ht).symm.trans (congrArg w.rotGetOpt em.symm))
theorem periodExtendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p n:Nat) (hd:p∣n) (hn:n≤w.length) (h:w.HasPeriod p) :
    (w.take n++w).HasPeriod p := by
  cases p with
  | zero=>
    apply (periodIndexPA shift unshift zero _ 0).mpr
    intro i hi;rfl
  | succ p=>
    let v:=w.take n++w
    have hp:0<p+1:=Nat.succ_pos _
    have H:=periodExtendReadPA shift unshift zero w (p+1) n hp hd hn h
    apply (periodModIffPA shift unshift zero v (p+1)).mpr
    intro i hi
    have hm:i%(p+1)≤i:=Nat.le_trans (Nat.le_add_left (i%(p+1)) ((p+1)*(i/(p+1)))) (Nat.le_of_eq (ofFnSplitNat hp i))
    have hm':i%(p+1)<v.length:=Nat.lt_of_le_of_lt hm hi
    have e:(i%(p+1))%(p+1)=i%(p+1):=by
      have g:=ofFnModMulAddCF (p+1) 0 (i%(p+1)) (Nat.mod_lt i hp)
      rw [Nat.zero_mul,Nat.zero_add] at g
      exact g
    exact (H i hi).trans ((congrArg w.rotGetOpt e.symm).trans (H _ hm').symm)
end Peanlib.ScopeListSum
