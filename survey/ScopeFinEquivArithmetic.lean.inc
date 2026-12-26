namespace Peanlib.ScopeListSum
universe u v

abbrev FEPair (P Q:Prop):Prop := (P→Q→False)→False
abbrev FEL := ∀ m n k:Nat,NLt k m→NLt k (m+n)
abbrev FER := ∀ m n k:Nat,NLt k n→NLt (m+k) (m+n)
abbrev FEGe := ∀ m k:Nat,NLe m (m+k)
abbrev FEDiff := ∀ m n k d:Nat,m+d=k→NLt k (m+n)→NLt d n
abbrev FECancel := ∀ m d k:Nat,m+d=m+k→d=k
abbrev FEPred := ∀ n k:Nat,NLt k (n+1)→NLe k n
abbrev FELast := ∀ n k:Nat,NLt k (n+1)→NLe n k→k=n
abbrev FESucc := ∀ n k:Nat,NLt k n→NLt (k+1) (n+1)
abbrev FEStrict := ∀ k:Nat,NLt k (k+1)
abbrev FECert := FEPair FEL (FEPair FER (FEPair FEGe (FEPair FEDiff (FEPair FECancel (FEPair FEPred (FEPair FELast (FEPair FESucc (FEStrict))))))))
theorem feLeft (c:FECert) {m n k:Nat} (h:k<m) : k<m+n := (nLtIff _ _).mp (fun no=>c (fun law _=>law m n k ((nLtIff _ _).mpr h) no))
theorem feRight (c:FECert) {m n k:Nat} (h:k<n) : m+k<m+n := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun law _=>law m n k ((nLtIff _ _).mpr h) no)))
theorem feGe (c:FECert) (m k:Nat) : m≤m+k := (nLeIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law m k no))))
theorem feDiff (c:FECert) {m n k d:Nat} (e:m+d=k) (h:k<m+n) : d<n := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law m n k d e ((nLtIff _ _).mpr h) no)))))
theorem feCancel (c:FECert) (m d k:Nat) (e:m+d=m+k) : d=k := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law m d k e))))))
theorem fePred (c:FECert) {n k:Nat} (h:k<n+1) : k≤n := (nLeIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n k ((nLtIff _ _).mpr h) no)))))))
theorem feLast (c:FECert) {n k:Nat} (h:k<n+1) (ge:n≤k) : k=n := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law n k ((nLtIff _ _).mpr h) ((nLeIff _ _).mpr ge)))))))))
theorem feSucc (c:FECert) {n k:Nat} (h:k<n) : k+1<n+1 := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n k ((nLtIff _ _).mpr h) no)))))))))
theorem feStrict (c:FECert) (k:Nat) : k<k+1 := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>law k no)))))))))
theorem feUndoCF (x z:Nat) : x+z-x=z := by
  induction x with
  | zero=>exact Nat.zero_add z
  | succ x ih=>exact (congrArg (fun a=>a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)
theorem feAddSubCF {x y:Nat} (h:x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩:=Nat.le.dest h
  have ez:z=y-x:=(feUndoCF x z).symm.trans (congrArg (fun w=>w-x) e)
  exact (congrArg (Nat.add x) ez).symm.trans e
theorem feUndoPA (c:FECert) (m k:Nat) : m+k-m=k := feCancel c m _ k (feAddSubCF (feGe c m k))
def finNatSplitCF (n k:Nat) : Fin n⊕Nat := if h:k<n then Sum.inl ⟨k,h⟩ else Sum.inr (k-n)
def finNatJoinCF (n:Nat) (x:Fin n⊕Nat) : Nat := x.elim Fin.val (n+·)
theorem finNatSplitLtPA (c:FECert) {n k:Nat} (h:k<n) : finNatSplitCF n k=Sum.inl ⟨k,h⟩ := by
  exact dif_pos (feLeft c (n:=0) h)
theorem finNatSplitGePA (c:FECert) {n k:Nat} (h:n≤k) : finNatSplitCF n k=Sum.inr (k-n) := by
  have hg:n≤k:=feAddSubCF h ▸ feGe c n (k-n)
  exact dif_neg (Nat.not_lt_of_ge hg)
theorem finNatLeftPA (c:FECert) (n:Nat) (x:Fin n⊕Nat) : finNatSplitCF n (finNatJoinCF n x)=x := by
  cases x with
  | inl i=>exact finNatSplitLtPA c i.isLt
  | inr k=>exact (finNatSplitGePA c (feGe c n k)).trans (congrArg Sum.inr (feUndoPA c n k))
theorem finNatRightPA (c:FECert) (n k:Nat) : finNatJoinCF n (finNatSplitCF n k)=k := by
  by_cases h:k<n
  · rw [finNatSplitLtPA c h];rfl
  · rw [finNatSplitGePA c (Nat.le_of_not_lt h)];exact feAddSubCF (Nat.le_of_not_lt h)
def finNatEquivCF (c:FECert) (n:Nat) : Fin n⊕Nat≃Nat := ⟨finNatJoinCF n,finNatSplitCF n,finNatLeftPA c n,finNatRightPA c n⟩
def finJoinCF (c:FECert) {m n:Nat} : Fin m⊕Fin n→Fin (m+n) := Sum.elim (fun i=>⟨i.val,feLeft c i.isLt⟩) (fun i=>⟨m+i.val,feRight c i.isLt⟩)
def finRightIndexCF (c:FECert) {m n:Nat} (i:Fin (m+n)) (h:m≤i.val) : Fin n := ⟨i.val-m,feDiff c (feAddSubCF h) i.isLt⟩
theorem finLeftEqCF {m n:Nat} (i:Fin (m+n)) (h:i.val<m) : Fin.castAdd n (i.castLT h)=i := Fin.eq_of_val_eq rfl
theorem finRightEqCF (c:FECert) {m n:Nat} (i:Fin (m+n)) (h:m≤i.val) : Fin.natAdd m (finRightIndexCF c i h)=i := Fin.eq_of_val_eq (feAddSubCF h)
def finSplitCF (c:FECert) {m n:Nat} (i:Fin (m+n)) : Fin m⊕Fin n :=
  if h:i.val<m then @Eq.rec (Fin (m+n)) (Fin.castAdd n (i.castLT h)) (fun _ _=>Fin m⊕Fin n) (Sum.inl (i.castLT h)) i (finLeftEqCF i h)
  else @Eq.rec (Fin (m+n)) (Fin.natAdd m (finRightIndexCF c i (Nat.le_of_not_lt h))) (fun _ _=>Fin m⊕Fin n) (Sum.inr (finRightIndexCF c i (Nat.le_of_not_lt h))) i (finRightEqCF c i (Nat.le_of_not_lt h))
theorem finConstTransportCF {α:Sort u} {β:Sort v} {a b:α} (e:a=b) (x:β) : (@Eq.rec α a (fun _ _=>β) x b e)=x := by cases e;rfl
theorem finSplitLeftAtPA (c:FECert) {m n:Nat} (i:Fin (m+n)) (h:i.val<m) : finSplitCF c i=Sum.inl (i.castLT h) := by
  unfold finSplitCF
  rw [dif_pos h]
theorem finSplitRightAtPA (c:FECert) {m n:Nat} (i:Fin (m+n)) (h:m≤i.val) : finSplitCF c i=Sum.inr (finRightIndexCF c i h) := by
  unfold finSplitCF
  rw [dif_neg (Nat.not_lt_of_ge h)]
  exact finConstTransportCF _ _
theorem finSplitCastAddPA (c:FECert) {m n:Nat} (i:Fin m) : finSplitCF c (Fin.castAdd n i)=Sum.inl i := finSplitLeftAtPA c _ i.isLt
theorem finSplitNatAddPA (c:FECert) {m n:Nat} (i:Fin n) : finSplitCF c (Fin.natAdd m i)=Sum.inr i :=
  (finSplitRightAtPA c _ (feGe c m i.val)).trans (congrArg Sum.inr (Fin.eq_of_val_eq (feUndoPA c m i.val)))
theorem finSumLeftPA (c:FECert) {m n:Nat} (x:Fin m⊕Fin n) : finSplitCF c (finJoinCF c x)=x := by
  cases x with
  | inl i=>exact finSplitCastAddPA c i
  | inr i=>exact finSplitNatAddPA c i
theorem finSumRightPA (c:FECert) {m n:Nat} (i:Fin (m+n)) : finJoinCF c (finSplitCF c i)=i := by
  by_cases h:i.val<m
  · rw [finSplitLeftAtPA c i h];exact finLeftEqCF i h
  · rw [finSplitRightAtPA c i (Nat.le_of_not_lt h)];exact finRightEqCF c i (Nat.le_of_not_lt h)
def finSumEquivCF (c:FECert) (m n:Nat) : Fin m⊕Fin n≃Fin (m+n) := ⟨finJoinCF c,finSplitCF c,finSumLeftPA c,finSumRightPA c⟩
def finFlipCF (c:FECert) {m n:Nat} (i:Fin (m+n)) : Fin (n+m) := finJoinCF c (finSplitCF c i).swap
theorem finFlipCastAddPA (c:FECert) {m n:Nat} (i:Fin m) : finFlipCF c (Fin.castAdd n i)=Fin.natAdd n i := by unfold finFlipCF;rw [finSplitCastAddPA c i];rfl
theorem finFlipNatAddPA (c:FECert) {m n:Nat} (i:Fin n) : finFlipCF c (Fin.natAdd m i)=Fin.castAdd m i := by unfold finFlipCF;rw [finSplitNatAddPA c i];rfl
theorem feForwardViaInv {α:Type u} {β:Type v} (e:α≃β) (x:α) (y:β) (h:e.invFun y=x) : e.toFun x=y := (congrArg e.toFun h).symm.trans (e.right_inv y)
theorem finNatIsLeftPA (c:FECert) (n k:Nat) : (finNatSplitCF n k).isLeft=decide (k<n) := by
  by_cases h:k<n
  · rw [finNatSplitLtPA c h,decide_eq_true h];rfl
  · rw [finNatSplitGePA c (Nat.le_of_not_lt h),decide_eq_false h];rfl
theorem finNatIsRightPA (c:FECert) (n k:Nat) : (finNatSplitCF n k).isRight=decide (n≤k) := by
  by_cases h:k<n
  · rw [finNatSplitLtPA c h,decide_eq_false (Nat.not_le_of_gt h)];rfl
  · rw [finNatSplitGePA c (Nat.le_of_not_lt h),decide_eq_true (Nat.le_of_not_lt h)];rfl
end Peanlib.ScopeListSum
