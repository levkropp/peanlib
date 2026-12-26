namespace Peanlib.ScopeListSum
universe u v
theorem fePredBoundPA (c:FECert) {n k:Nat} (hp:0<k) (hk:k<n+1) : k-1<n := by
  have h1:1≤k:=hp
  apply feDiff c (m:=1) (n:=n) (k:=k) (d:=k-1) (feAddSubCF h1)
  exact (Nat.add_comm n 1) ▸ hk
def feBelowIndex (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:j<i) : Fin n := ⟨j.val,Nat.lt_of_lt_of_le h (fePred c i.isLt)⟩
def feAboveIndex (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:i<j) : Fin n := ⟨j.val-1,fePredBoundPA c (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h) j.isLt⟩
theorem fePredSplitPA (_c:FECert) {k:Nat} (hp:0<k) : (k-1)+1=k := (Nat.add_comm _ _).trans (feAddSubCF hp)
theorem feBelowEqPA (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:j<i) : i.succAbove (feBelowIndex c i j h)=j := by
  unfold Fin.succAbove
  rw [if_pos (show (feBelowIndex c i j h).castSucc<i from h)]
  exact Fin.eq_of_val_eq rfl
theorem feAboveEqPA (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:i<j) : i.succAbove (feAboveIndex c i j h)=j := by
  have split:=fePredSplitPA c (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h)
  have hs:i.val<(j.val-1)+1:=split.symm ▸ h
  have hg:i.val≤j.val-1:=fePred c hs
  unfold Fin.succAbove
  rw [if_neg (show ¬(feAboveIndex c i j h).castSucc<i from Nat.not_lt_of_ge hg)]
  exact Fin.eq_of_val_eq split
theorem feAboveOfNeCF {n:Nat} (i j:Fin (n+1)) (h:j≠i) (hl:¬j<i) : i<j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hl) (fun e=>h (Fin.eq_of_val_eq e.symm))
def feInsertCF (c:FECert) {n:Nat} {α:Fin (n+1)→Sort u} (i:Fin (n+1)) (x:α i) (p:∀ j:Fin n,α (i.succAbove j)) (j:Fin (n+1)) : α j :=
  if h:j=i then Eq.rec x h.symm
  else if hl:j<i then (feBelowEqPA c i j hl) ▸ p (feBelowIndex c i j hl)
  else (feAboveEqPA c i j (feAboveOfNeCF i j h hl)) ▸ p (feAboveIndex c i j (feAboveOfNeCF i j h hl))
def feRemoveCF (c:FECert) {n:Nat} (i j:Fin (n+1)) : Option (Fin n) := @feInsertCF c n (fun _=>Option (Fin n)) i none some j
def feRestoreCF {n:Nat} (i:Fin (n+1)) (o:Option (Fin n)) : Fin (n+1) := o.casesOn i (Fin.succAbove i)
theorem feRemoveAtPA (c:FECert) {n:Nat} (i:Fin (n+1)) : feRemoveCF c i i=none := by unfold feRemoveCF feInsertCF;rw [dif_pos rfl]
theorem feRemoveBelowPA (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:j<i) : feRemoveCF c i j=some (feBelowIndex c i j h) := by
  have ne:j≠i:=by intro e;subst j;exact Nat.lt_irrefl _ h
  unfold feRemoveCF feInsertCF
  rw [dif_neg ne,dif_pos h]
  exact finConstTransportCF _ _
theorem feRemoveAbovePA (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:i<j) : feRemoveCF c i j=some (feAboveIndex c i j h) := by
  have ne:j≠i:=by intro e;subst j;exact Nat.lt_irrefl _ h
  have nh:¬j<i:=Nat.not_lt_of_ge (Nat.le_of_lt h)
  unfold feRemoveCF feInsertCF
  rw [dif_neg ne,dif_neg nh]
  exact finConstTransportCF _ _
theorem feRemoveSuccPA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:Fin n) : feRemoveCF c i (i.succAbove j)=some j := by
  by_cases h:j.val<i.val
  · have hs:i.succAbove j=j.castSucc:=if_pos (show j.castSucc<i from h)
    have hb:i.succAbove j<i:=hs.symm ▸ h
    have ev:(i.succAbove j).val=j.val:=congrArg Fin.val hs
    exact (feRemoveBelowPA c i (i.succAbove j) hb).trans (congrArg some (Fin.eq_of_val_eq ev))
  · have hs:i.succAbove j=j.succ:=if_neg (show ¬j.castSucc<i from h)
    have hb:i<i.succAbove j:=hs.symm ▸ Nat.lt_succ_of_le (Nat.le_of_not_lt h)
    exact (feRemoveAbovePA c i (i.succAbove j) hb).trans (congrArg some (Fin.eq_of_val_eq ((congrArg (fun k:Fin (n+1)=>k.val-1) hs).trans rfl)))
theorem feRemoveLeftPA (c:FECert) {n:Nat} (i j:Fin (n+1)) : feRestoreCF i (feRemoveCF c i j)=j := by
  by_cases e:j=i
  · subst j;rw [feRemoveAtPA c i];rfl
  · by_cases hl:j<i
    · rw [feRemoveBelowPA c i j hl];exact feBelowEqPA c i j hl
    · have hg:=feAboveOfNeCF i j e hl
      rw [feRemoveAbovePA c i j hg];exact feAboveEqPA c i j hg
theorem feRemoveRightPA (c:FECert) {n:Nat} (i:Fin (n+1)) (o:Option (Fin n)) : feRemoveCF c i (feRestoreCF i o)=o := by
  cases o with
  | none=>exact feRemoveAtPA c i
  | some j=>exact feRemoveSuccPA c i j
def feRemoveEquivCF (c:FECert) {n:Nat} (i:Fin (n+1)) : Fin (n+1)≃Option (Fin n) := ⟨feRemoveCF c i,feRestoreCF i,feRemoveLeftPA c i,feRemoveRightPA c i⟩
theorem feSuccBelowCF {n:Nat} {i:Fin (n+1)} {j:Fin n} (h:j.castSucc<i) : i.succAbove j=j.castSucc := if_pos h
theorem feSuccAboveCF {n:Nat} {i:Fin (n+1)} {j:Fin n} (h:i≤j.castSucc) : i.succAbove j=j.succ := if_neg (Nat.not_lt_of_ge h)
theorem feRemoveEqSomePA (c:FECert) {n:Nat} (i j:Fin (n+1)) (k:Fin n) : feRemoveCF c i j=some k ↔ j=i.succAbove k :=
  ⟨fun h=>(feRemoveLeftPA c i j).symm.trans (congrArg (feRestoreCF i) h),fun h=>h.symm ▸ feRemoveSuccPA c i k⟩
theorem feRemoveEqNonePA (c:FECert) {n:Nat} (i j:Fin (n+1)) : feRemoveCF c i j=none ↔ i=j :=
  ⟨fun h=>((feRemoveLeftPA c i j).symm.trans (congrArg (feRestoreCF i) h)).symm,fun h=>h ▸ feRemoveAtPA c i⟩
theorem feRemoveBelowCastPA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:Fin n) (h:j.castSucc<i) : feRemoveCF c i j.castSucc=some j := by
  exact (feRemoveEqSomePA c i j.castSucc j).mpr (feSuccBelowCF h).symm
theorem feRemoveAboveSuccPA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:Fin n) (h:i≤j.castSucc) : feRemoveCF c i j.succ=some j := by
  exact (feRemoveEqSomePA c i j.succ j).mpr (feSuccAboveCF h).symm
theorem feSuccZeroPA (c:FECert) {n:Nat} (j:Fin n) : (⟨0,Nat.zero_lt_succ n⟩:Fin (n+1)).succAbove j=j.succ := by
  have hg:0≤j.val:=by have h:=feGe c 0 j.val;rw [Nat.zero_add] at h;exact h
  exact feSuccAboveCF hg
theorem feSuccLastPA (c:FECert) {n:Nat} (j:Fin n) : (Fin.last n).succAbove j=j.castSucc := feSuccBelowCF (feLeft c (n:=0) j.isLt)
theorem feRemoveLastNonlastPA (c:FECert) {n:Nat} (i:Fin (n+1)) (h:i≠Fin.last n) : feRemoveCF c (Fin.last n) i=some (i.castLT (finRotNonlastBoundPA c i h)) := by
  exact (feRemoveEqSomePA c (Fin.last n) i _).mpr (feSuccLastPA c (i.castLT (finRotNonlastBoundPA c i h))).symm
end Peanlib.ScopeListSum
