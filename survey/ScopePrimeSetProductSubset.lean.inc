namespace Peanlib.ScopeListSum

theorem primeSetDvdTrans {a b c : Nat} (h : a∣b) (g : b∣c) : a∣c := by
  obtain ⟨x,e⟩ := h
  obtain ⟨y,f⟩ := g
  exact ⟨x*y,f.trans ((congrArg (·*y) e).trans (mulAssoc _ _ _))⟩

theorem factorNodupSubsetProductDvd (l r : List Nat) (h : l.Nodup) (sub : ∀ p∈l,p∈r) : prodNat l∣prodNat r := by
  induction h generalizing r with
  | nil => exact ⟨prodNat r,(Nat.one_mul _).symm⟩
  | @cons a l notmem nd ih =>
    obtain ⟨r',pr,subr⟩ := permSplitMember (sub a (List.Mem.head _))
    have sub' : ∀ p∈l,p∈r' := by
      intro p hp
      have hp' : p∈a::r' := by
        let : Decidable (p∈a::r') := factorsMemDec _ _
        apply Decidable.byContradiction
        intro no
        have eq := (permCountPerm pr p).trans (permCountZero p _ no)
        exact Nat.not_lt_zero _ (Eq.mp (congrArg (fun t=>0<t) eq) (permCountPos (sub p (List.Mem.tail _ hp))))
      cases hp' with
      | head => exact False.elim (notmem a hp rfl)
      | tail _ h => exact h
    obtain ⟨q,eq⟩ := ih r' sub'
    exact ⟨q,(prodPermValue pr).trans ((congrArg (a*·) eq).trans (mulAssoc _ _ _).symm)⟩

theorem primeSetProductDvdValue (app : AppendLaw) (product : FactorProductLaw) (n : Nat) : prodNat ((cleanPrimeFactorsList n).dedup.map id)∣n := by
  by_cases e : n=0
  · exact ⟨0, e.trans (Nat.mul_zero _).symm⟩
  · have d := sublistProductDvd (factorDedupSublist (cleanPrimeFactorsList n))
    exact Eq.mp (congrArg₂ (fun a b=>a∣b) (factorProdMapId _).symm (cleanFactorsProductValue app product n e)) d

theorem primeSetProductForward (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (n k p : Nat) (hk : k≠0)
    (h : prodNat ((cleanPrimeFactorsList n).dedup.map id)∣k) (hp : p∈(cleanPrimeFactorsList n).dedup) : p∈(cleanPrimeFactorsList k).dedup := by
  have pp := factorPrimeAtMember base evenLaw advance terminal leastPrime ((factorDedupMem p _).mp hp)
  have d := memberProductDvdValue app member (cleanPrimeFactorsList n).dedup p hp
  have dk := primeSetDvdTrans d (Eq.mp (congrArg (fun x=>x∣k) (factorProdMapId _)) h)
  exact (factorDedupMem p _).mpr (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs hk pp dk)

theorem primeSetProductBackward (app : AppendLaw) (product : FactorProductLaw) (n k : Nat)
    (h : ∀ {p:Nat},p∈(cleanPrimeFactorsList n).dedup→p∈(cleanPrimeFactorsList k).dedup) : prodNat ((cleanPrimeFactorsList n).dedup.map id)∣k := by
  have d := factorNodupSubsetProductDvd _ _ (factorDedupNodup _) (fun p hp=>h hp)
  have d' := Eq.mp (congrArg₂ (fun a b=>a∣b) (factorProdMapId _).symm (factorProdMapId _).symm) d
  exact primeSetDvdTrans d' (primeSetProductDvdValue app product k)
end Peanlib.ScopeListSum
