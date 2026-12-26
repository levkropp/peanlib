namespace Peanlib.ScopeListSum
universe u
def finRotForwardCF (c:FECert) {n:Nat} (i:Fin (n+1)) : Fin (n+1) := Fin.cast (Nat.add_comm 1 n) (finFlipCF c i)
theorem finRotLtPA (c:FECert) {n k:Nat} (h:k<n) : finRotForwardCF c (⟨k,feLeft c (n:=1) h⟩:Fin (n+1))=⟨k+1,feSucc c h⟩ := by
  have e:=congrArg (Fin.cast (Nat.add_comm 1 n)) (finFlipCastAddPA c (n:=1) (⟨k,h⟩:Fin n))
  exact e.trans (Fin.eq_of_val_eq (Nat.add_comm 1 k))
theorem finRotLastPA (c:FECert) (n:Nat) : finRotForwardCF c (Fin.last n)=⟨0,Nat.zero_lt_succ n⟩ := by
  have e:=congrArg (Fin.cast (Nat.add_comm 1 n)) (finFlipNatAddPA c (m:=n) (⟨0,Nat.zero_lt_succ 0⟩:Fin 1))
  exact e
theorem finRotNonlastBoundPA (c:FECert) {n:Nat} (i:Fin (n+1)) (h:i≠Fin.last n) : i.val<n := by
  apply Decidable.byContradiction
  intro hn
  exact h (Fin.eq_of_val_eq (feLast c i.isLt (Nat.le_of_not_lt hn)))
theorem finRotValNonlastPA (c:FECert) {n:Nat} (i:Fin (n+1)) (h:i≠Fin.last n) : (finRotForwardCF c i).val=i.val+1 := congrArg Fin.val (finRotLtPA c (finRotNonlastBoundPA c i h))
theorem finRotValPA (c:FECert) {n:Nat} (i:Fin (n+1)) : (finRotForwardCF c i).val=if i=Fin.last n then 0 else i.val+1 := by
  by_cases h:i=Fin.last n
  · subst i;rw [if_pos rfl];exact congrArg Fin.val (finRotLastPA c n)
  · rw [if_neg h];exact finRotValNonlastPA c i h
theorem finRotLtIffPA (c:FECert) {n:Nat} (i:Fin (n+1)) : i.val<(finRotForwardCF c i).val ↔ i≠Fin.last n := by
  constructor
  · intro h e;subst i
    have e0:=congrArg Fin.val (finRotLastPA c n)
    exact Nat.not_lt_zero _ (e0 ▸ h)
  · intro h
    rw [finRotValNonlastPA c i h]
    exact feStrict c i.val
end Peanlib.ScopeListSum
