namespace Peanlib.ScopeListSum
universe u v
abbrev FMRG (n m r:Nat):=FEPair (m=0  →  r=n) (NLt 0 m  →  FEPair (NLt r m) (NEx fun q=>m*q+r=n))
abbrev FMSmall := ∀ n k r:Nat,FMRG k n r → NLt k n → r=k
abbrev FMSelf := ∀ n r:Nat,FMRG n n r → NLt 0 n → r=0
abbrev FMAdd := ∀ n k r:Nat,FMRG (n+k) n r → NLt k n → r=k
abbrev FMZero := ∀ m r:Nat,FMRG 0 m r → r=0
abbrev FMCert := FEPair FECert (FEPair FMSmall (FEPair FMSelf (FEPair FMAdd FMZero)))
theorem fmBase (c:FMCert) : FECert := fun no=>c (fun b _=>b no)
theorem fmSplitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) : m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih=>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (feAddSubCF h)
    · rw [dif_neg h,dif_neg h];exact Nat.zero_add _
theorem fmSplitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact fmSplitFuel m hm _ n _
theorem fmRemSmallCF {m n:Nat} (h:n<m) : Nat.modCore n m=n := by
  have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
theorem fmSplitNat {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+n%m=n := by
  have e:n%m=Nat.modCore n m:=by
    cases n with
    | zero=>exact (fmRemSmallCF hm).symm
    | succ n=>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (fmRemSmallCF (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (fmSplitCore hm n)
theorem fmModZeroCF (n:Nat) : n%0=n := by
  cases n with
  | zero=>rfl
  | succ n=>
    change (if 0≤n.succ then Nat.modCore n.succ 0 else n.succ)=n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _),dif_neg (Nat.not_lt_zero _)]
theorem fmRemGraph (n m:Nat) : FMRG n m (n%m) := by
  intro h;apply h
  · intro e;cases e;exact fmModZeroCF n
  · intro hp no
    have hm:0<m:=(nLtIff _ _).mp hp
    apply no ((nLtIff _ _).mpr (Nat.mod_lt _ hm))
    intro reject;exact reject (n/m) (fmSplitNat hm n)
theorem fmSmallPA (c:FMCert) {n k:Nat} (h:k<n) : k%n=k := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun law _=>no (law n k (k%n) (fmRemGraph k n) ((nLtIff _ _).mpr h))))
theorem fmSelfPA (c:FMCert) {n:Nat} (h:0<n) : n%n=0 := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun _ r=>r (fun law _=>no (law n (n%n) (fmRemGraph n n) ((nLtIff _ _).mpr h)))))
theorem fmAddPA (c:FMCert) {n k:Nat} (h:k<n) : (n+k)%n=k := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law n k ((n+k)%n) (fmRemGraph (n+k) n) ((nLtIff _ _).mpr h))))))
theorem fmZeroPA (c:FMCert) (n:Nat) : 0%n=0 := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ law=>no (law n (0%n) (fmRemGraph 0 n))))))
theorem feFlipInvPA (c:FECert) {m n:Nat} (i:Fin (m+n)) : finFlipCF c (finFlipCF c i)=i := by
  unfold finFlipCF
  rw [finSumLeftPA c]
  have hs:((finSplitCF c i).swap).swap=finSplitCF c i:=by cases finSplitCF c i <;> rfl
  rw [hs]
  exact finSumRightPA c i
def finRotBackCF (c:FECert) {n:Nat} (i:Fin (n+1)) : Fin (n+1) := finFlipCF c (Fin.cast (Nat.add_comm n 1) i)
theorem feRotLeftPA (c:FECert) {n:Nat} (i:Fin (n+1)) : finRotBackCF c (finRotForwardCF c i)=i := by
  exact feFlipInvPA c i
theorem feRotRightPA (c:FECert) {n:Nat} (i:Fin (n+1)) : finRotForwardCF c (finRotBackCF c i)=i := by
  exact congrArg (Fin.cast (Nat.add_comm 1 n)) (feFlipInvPA c (Fin.cast (Nat.add_comm n 1) i))
def feRotateEquivCF (c:FECert) : ∀ n:Nat,Equiv.Perm (Fin n)
  | 0=>Equiv.refl _
  | _n+1=>⟨finRotForwardCF c,finRotBackCF c,feRotLeftPA c,feRotRightPA c⟩
def feOneCF {n:Nat} (i:Fin n) : Fin n := ⟨1%n,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
def feZeroCF (n:Nat) (h:0<n) : Fin n := ⟨0%n,Nat.mod_lt _ h⟩
theorem feRotBackZeroPA (c:FECert) {n:Nat} (i:Fin (n+1)) (h:i.val=0) : (finRotBackCF c i).val=n := by
  have e:Fin.cast (Nat.add_comm n 1) i=Fin.castAdd n (⟨0,Nat.zero_lt_succ 0⟩:Fin 1):=Fin.eq_of_val_eq h
  unfold finRotBackCF
  rw [e,finFlipCastAddPA c]
  rfl
theorem feRotBackPosPA (c:FECert) {n:Nat} (i:Fin (n+1)) (h:0<i.val) : (finRotBackCF c i).val=i.val-1 := by
  unfold finRotBackCF finFlipCF
  rw [finSplitRightAtPA c _ (Nat.succ_le_of_lt h)]
  rfl
theorem feRotAddOnePA (c:FMCert) {n:Nat} (i:Fin n) : (feRotateEquivCF (fmBase c) n).toFun i=Fin.add i (feOneCF i) := by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    cases n with
    | zero=>
      have hi:i=Fin.last 0:=Fin.eq_of_val_eq (feLast (fmBase c) i.isLt (Nat.zero_le _))
      subst i
      apply Fin.eq_of_val_eq
      exact congrArg Fin.val (finRotLastPA (fmBase c) 0)
    | succ n=>
      have h1:1<(n+1)+1:=feSucc (fmBase c) (Nat.zero_lt_succ n)
      have e1:=fmSmallPA c h1
      apply Fin.eq_of_val_eq
      change (finRotForwardCF (fmBase c) i).val=(i.val+(1%((n+1)+1)))%((n+1)+1)
      rw [e1]
      by_cases he:i=Fin.last (n+1)
      · subst i
        exact (congrArg Fin.val (finRotLastPA (fmBase c) (n+1))).trans (fmSelfPA c (Nat.zero_lt_succ (n+1))).symm
      · exact (finRotValNonlastPA (fmBase c) i he).trans (fmSmallPA c (feSucc (fmBase c) (finRotNonlastBoundPA (fmBase c) i he))).symm
theorem fmPredBoundPA (c:FECert) {n k:Nat} (hp:0<k) (hk:k<n+1) : k-1<n := by
  apply feDiff c (m:=1) (n:=n) (k:=k) (d:=k-1) (feAddSubCF hp)
  exact (Nat.add_comm n 1) ▸ hk
theorem feRotSubOnePA (c:FMCert) {n:Nat} (i:Fin n) : (feRotateEquivCF (fmBase c) n).invFun i=Fin.sub i (feOneCF i) := by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    cases n with
    | zero=>
      have hi:i=Fin.last 0:=Fin.eq_of_val_eq (feLast (fmBase c) i.isLt (Nat.zero_le _))
      subst i
      exact Fin.eq_of_val_eq (feRotBackZeroPA (fmBase c) (Fin.last 0) rfl)
    | succ n=>
      have h1:1<(n+1)+1:=feSucc (fmBase c) (Nat.zero_lt_succ n)
      have e1:=fmSmallPA c h1
      apply Fin.eq_of_val_eq
      change (finRotBackCF (fmBase c) i).val=(((n+1)+1)-(1%((n+1)+1))+i.val)%((n+1)+1)
      rw [e1]
      change (finRotBackCF (fmBase c) i).val=((n+1)+i.val)%((n+1)+1)
      by_cases he:i.val=0
      · exact (feRotBackZeroPA (fmBase c) i he).trans ((congrArg (fun k=>((n+1)+k)%((n+1)+1)) he).trans (fmSmallPA c (feStrict (fmBase c) (n+1)))).symm
      · have hp:0<i.val:=Nat.pos_of_ne_zero he
        have ep:(i.val-1)+1=i.val:=(Nat.add_comm _ _).trans (feAddSubCF hp)
        have eb:i.val-1<(n+1)+1:=Nat.lt_trans (fmPredBoundPA (fmBase c) hp i.isLt) (feStrict (fmBase c) (n+1))
        have e:(n+1)+i.val=((n+1)+1)+(i.val-1):=(congrArg (Nat.add (n+1)) ep.symm).trans ((Nat.add_assoc _ _ _).symm.trans (Nat.add_right_comm _ _ 1))
        exact (feRotBackPosPA (fmBase c) i hp).trans ((congrArg (fun k=>k%((n+1)+1)) e).trans (fmAddPA c eb)).symm
theorem feRotApplyZeroPA (c:FMCert) (n:Nat) : (feRotateEquivCF (fmBase c) (n+1)).toFun (feZeroCF (n+1) (Nat.zero_lt_succ n))=feOneCF (feZeroCF (n+1) (Nat.zero_lt_succ n)) := by
  apply (feRotAddOnePA c _).trans
  apply Fin.eq_of_val_eq
  change ((0%(n+1))+(1%(n+1)))%(n+1)=1%(n+1)
  rw [fmZeroPA c (n+1),Nat.zero_add]
  exact fmSmallPA c (Nat.mod_lt _ (Nat.zero_lt_succ n))
theorem feNegOneLastPA (c:FMCert) {n:Nat} (i:Fin (n+1)) : -feOneCF i=Fin.last n := by
  cases n with
  | zero=>
    apply Fin.eq_of_val_eq
    change (1-(1%1))%1=0
    exact (congrArg (fun k:Nat=>(1-k)%1) (fmSelfPA c (Nat.zero_lt_succ 0))).trans (fmSelfPA c (Nat.zero_lt_succ 0))
  | succ n=>
    have h1:1<(n+1)+1:=feSucc (fmBase c) (Nat.zero_lt_succ n)
    apply Fin.eq_of_val_eq
    change (((n+1)+1)-(1%((n+1)+1)))%((n+1)+1)=n+1
    rw [fmSmallPA c h1]
    exact fmSmallPA c (feStrict (fmBase c) (n+1))
theorem feRotNegLastIffPA (c:FMCert) {n:Nat} (i:Fin n) : i.val<((feRotateEquivCF (fmBase c) n).toFun i).val ↔ i≠ -feOneCF i := by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>rw [feNegOneLastPA c i];exact finRotLtIffPA (fmBase c) i
theorem feValPosPA (c:FMCert) {n:Nat} (i:Fin n) (hn:0<n) (h:i≠feZeroCF n hn) : 0<i.val := by
  apply Nat.pos_of_ne_zero
  intro he;exact h (Fin.eq_of_val_eq (he.trans (fmZeroPA c n).symm))
theorem feRotSymmNonzeroPA (c:FMCert) {n:Nat} (i:Fin n) (hn:0<n) (h:i≠feZeroCF n hn) : ((feRotateEquivCF (fmBase c) n).invFun i).val=i.val-1 := by
  have hp:=feValPosPA c i hn h
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>exact feRotBackPosPA (fmBase c) i hp
theorem feRotSymmLtPA (c:FMCert) {n:Nat} (i:Fin n) (hn:0<n) : ((feRotateEquivCF (fmBase c) n).invFun i).val<i.val ↔ i≠feZeroCF n hn := by
  constructor
  · intro hl e
    have e0:i.val=0:=(congrArg Fin.val e).trans (fmZeroPA c n)
    exact Nat.not_lt_zero _ (e0 ▸ hl)
  · intro h
    rw [feRotSymmNonzeroPA c i hn h]
    have hp:=feValPosPA c i hn h
    have eqv:(i.val-1)+1=i.val:=(Nat.add_comm _ _).trans (feAddSubCF hp)
    exact eqv ▸ feStrict (fmBase c) (i.val-1)
end Peanlib.ScopeListSum
