namespace Peanlib.ScopeListSum
universe u
def fePredAboveCF (c:FECert) {n:Nat} (p:Fin n) (j:Fin (n+1)) : Fin n :=
  if h:p.castSucc<j then ⟨j.val-1,fePredBoundPA c (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h) j.isLt⟩
  else ⟨j.val,Nat.lt_of_le_of_lt (Nat.le_of_not_lt h) p.isLt⟩
theorem feRemoveNeLastPA (c:FECert) {n:Nat} (i j:Fin (n+1)) (hi:i≠Fin.last n) (hj:j≠i) :
    feRemoveCF c i j=some (fePredAboveCF c (i.castLT (finRotNonlastBoundPA c i hi)) j) := by
  by_cases h:j<i
  · rw [feRemoveBelowPA c i j h]
    unfold fePredAboveCF
    rw [dif_neg (show ¬(i.castLT (finRotNonlastBoundPA c i hi)).castSucc<j from Nat.not_lt_of_ge (Nat.le_of_lt h))]
    rfl
  · have hh:=feAboveOfNeCF i j hj h
    rw [feRemoveAbovePA c i j hh]
    unfold fePredAboveCF
    rw [dif_pos (show (i.castLT (finRotNonlastBoundPA c i hi)).castSucc<j from hh)]
    rfl
theorem feSuccNePA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:Fin n) : i.succAbove j≠i := by
  intro h
  have e:some j=none:=(feRemoveSuccPA c i j).symm.trans ((congrArg (feRemoveCF c i) h).trans (feRemoveAtPA c i))
  exact nomatch e
theorem feRemoveIsSomePA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:{j:Fin (n+1) // j≠i}) : (feRemoveCF c i j.1).isSome := by
  cases h:feRemoveCF c i j.1 with
  | none=>exact False.elim (j.2 ((feRemoveEqNonePA c i j.1).mp h).symm)
  | some k=>rfl
def feSuccSubtypeGetCF (c:FECert) {n:Nat} (i:Fin (n+1)) (j:{j:Fin (n+1) // j≠i}) : Fin n := (feRemoveCF c i j.1).get (feRemoveIsSomePA c i j)
theorem feSomeGetCF {α:Type u} (o:Option α) (h:o.isSome) : some (o.get h)=o := by
  cases o with
  | none=>exact False.elim (Bool.noConfusion h)
  | some a=>rfl
theorem feSubtypeGetPA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:{j:Fin (n+1) // j≠i}) {k:Fin n} (h:feRemoveCF c i j.1=some k) : feSuccSubtypeGetCF c i j=k :=
  Option.some.inj ((feSomeGetCF _ _).trans h)
def feSuccSubtypeCF (c:FECert) {n:Nat} (i:Fin (n+1)) : Fin n≃{j:Fin (n+1) // j≠i} where
  toFun:=fun j=>⟨i.succAbove j,feSuccNePA c i j⟩
  invFun:=feSuccSubtypeGetCF c i
  left_inv:=fun j=>feSubtypeGetPA c i _ (feRemoveSuccPA c i j)
  right_inv:=fun j=>Subtype.ext ((feRemoveEqSomePA c i j.1 (feSuccSubtypeGetCF c i j)).mp (feSomeGetCF _ _).symm).symm
end Peanlib.ScopeListSum
