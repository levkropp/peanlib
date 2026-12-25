namespace Peanlib.ScopeListSum

theorem sublistProductDvd {l r : List Nat} (h : List.Sublist l r) : prodNat l ∣ prodNat r := by
  induction h with
  | slnil => exact ⟨1,rfl⟩
  | cons a h ih =>
    obtain ⟨q,e⟩ := ih
    exact ⟨a*q, (congrArg (a*·) e).trans ((mulAssoc a _ q).symm.trans
      ((congrArg (·*q) (Nat.mul_comm a _)).trans (mulAssoc _ a q)))⟩
  | cons_cons a h ih =>
    obtain ⟨q,e⟩ := ih
    exact ⟨q,(congrArg (a*·) e).trans (mulAssoc a _ q).symm⟩

theorem subpermProductDvd {l r : List Nat} (h : List.Subperm l r) : prodNat l ∣ prodNat r := by
  obtain ⟨s,hperm,hsub⟩ := h
  exact Eq.mp (congrArg (fun x=>x∣prodNat r) (prodPermValue hperm)) (sublistProductDvd hsub)

end Peanlib.ScopeListSum

