namespace Peanlib.ScopeListSum

theorem properListStrict (n : Nat) : (properDivisorNatList n).Pairwise (·<·) := by
  cases n with
  | zero => exact List.Pairwise.nil
  | succ n => exact divNatFilterPairwise _ _ (divisorRangeStrict (fun _ _ h=>h) 1 n)

theorem cleanProperSumPrime (app : AppendLaw) (bounds : DivScalarBoundsLaw) (one : OneDvdLaw)
    (lower : SumMemberLowerLaw) (n : Nat) : properPlainSum n=1 ↔ CleanNatPrime n := by
  constructor
  · intro h
    have big : 1<n := by
      cases n with
      | zero => exact False.elim (Nat.noConfusion h)
      | succ n =>
        cases n with
        | zero => exact False.elim (Nat.noConfusion h)
        | succ n => exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
    apply (Peanlib.MathlibView.primeIff n).mp
    refine ⟨big,?_⟩
    intro d hd
    by_cases e : d=n
    · exact Or.inr e
    · apply Or.inl
      have b := divScalarBoundsValue bounds n d (Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) big)) hd
      have hm := properScalarBackward bounds n d hd (Nat.lt_of_le_of_ne b.2 e)
      have le := sigmaSumMemberLower app lower (properDivisorNatList n) hm
      have he : sumNat (properDivisorNatList n)=1 := (sigmaMapIdSum _).symm.trans h
      exact Nat.le_antisymm (Eq.mp (congrArg (Nat.le d) he) le) b.1
  · intro h
    have hp := (Peanlib.MathlibView.primeIff n).mpr h
    have eq : properDivisorNatList n=[1] := by
      apply ascendingNatExt
      · exact properListStrict n
      · exact List.Pairwise.cons (fun _ h=>False.elim (by cases h)) List.Pairwise.nil
      · intro d
        constructor
        · intro hd
          cases hp.2 d (properNatPosBound hd).2.2 with
          | inl e => exact Eq.mpr (congrArg (fun x=>x∈[1]) e) (List.Mem.head [])
          | inr e => exact False.elim (Nat.ne_of_lt (properNatPosBound hd).2.1 e)
        · intro hd
          cases genericConsCases hd with
          | inl e => exact Eq.mpr (congrArg (fun x=>x∈properDivisorNatList n) e) (properScalarOneMem bounds one n hp.1)
          | inr no => cases no
    exact (sigmaMapIdSum _).trans (congrArg sumNat eq)

theorem sumMemberDirect (l : List Nat) (d : Nat) (h:d∈l) : d≤sumNat l := by
  induction h with
  | head l => exact Nat.le_add_right _ _
  | tail a h ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem sumTwoDistinctMembers (l : List Nat) (a b : Nat) (ha:a∈l) (hb:b∈l) (hne:a≠b) :
    a+b≤sumNat l := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    cases genericConsCases ha with
    | inl ea =>
      subst c
      cases genericConsCases hb with
      | inl eb => exact False.elim (hne eb.symm)
      | inr hb => exact Nat.add_le_add_left (sumMemberDirect l b hb) a
    | inr ha =>
      cases genericConsCases hb with
      | inl eb =>
        have small := sumMemberDirect l a ha
        subst c
        exact Eq.mpr (congrArg (fun t=>t≤sumNat (b::l)) (Nat.add_comm a b))
          (Nat.add_le_add_left small b)
      | inr hb => exact Nat.le_trans (ih ha hb) (Nat.le_add_left _ _)

theorem cleanProperSumDvd (bounds : DivScalarBoundsLaw) (one : OneDvdLaw) (n : Nat)
    (h:properPlainSum n∣n) : properPlainSum n=1 ∨ properPlainSum n=n := by
  cases n with
  | zero => exact Or.inr rfl
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨k,e⟩ := h
      have no : 1=0 := e.trans (Nat.zero_mul k)
      exact False.elim (Nat.noConfusion no)
    | succ n =>
      let N := n.succ.succ
      let s := properPlainSum N
      change s=1 ∨ s=N
      by_cases es:s=N
      · exact Or.inr es
      · apply Or.inl
        apply Decidable.byContradiction
        intro ne
        have b := divScalarBoundsValue bounds N s (fun e=>Nat.noConfusion e) h
        have hm := properScalarBackward bounds N s h (Nat.lt_of_le_of_ne b.2 es)
        have ho := properScalarOneMem bounds one N (Nat.succ_lt_succ (Nat.zero_lt_succ _))
        have le := sumTwoDistinctMembers (properDivisorNatList N) 1 s ho hm (fun e=>ne e.symm)
        have eq : sumNat (properDivisorNatList N)=s := (sigmaMapIdSum _).symm
        have impossible := Eq.mp (congrArg (Nat.le (1+s)) eq) le
        exact Nat.not_succ_le_self s (Eq.mp (congrArg (fun t=>t≤s) (Nat.add_comm 1 s)) impossible)

end Peanlib.ScopeListSum
