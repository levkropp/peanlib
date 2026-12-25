namespace Peanlib.ScopeListSum

abbrev countPowProduct (s l : List Nat) := prodNat (s.map (fun p => Nat.pow p (permCount p l)))

theorem factorMapNatCongr (f g : Nat→Nat) (l : List Nat) (h : ∀ p∈l,f p=g p) : l.map f=l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg₂ List.cons (h a (List.Mem.head _)) (ih (fun p hp=>h p (List.Mem.tail _ hp)))

theorem factorPowCountAbsent (a : Nat) (l s : List Nat) (h : a∉s) : countPowProduct s (a::l)=countPowProduct s l := by
  apply congrArg prodNat
  apply factorMapNatCongr
  intro p hp
  have ne : p≠a := fun eq=>h (Eq.mp (congrArg (fun t=>t∈s) eq) hp)
  exact congrArg (Nat.pow p) (if_neg ne)

theorem factorPowCountPresent (a : Nat) (l s : List Nat) (nd : s.Nodup) (h : a∈s) : countPowProduct s (a::l)=a*countPowProduct s l := by
  induction nd with
  | nil => cases h
  | @cons p s all nd ih =>
    by_cases e : p=a
    · subst p
      have tail := factorPowCountAbsent a l s (fun hm=>all a hm rfl)
      change Nat.pow a (if a=a then permCount a l+1 else permCount a l)*countPowProduct s (a::l)=a*(Nat.pow a (permCount a l)*countPowProduct s l)
      rw [if_pos rfl,tail]
      change (Nat.pow a (permCount a l)*a)*countPowProduct s l=a*(Nat.pow a (permCount a l)*countPowProduct s l)
      exact (congrArg (·*countPowProduct s l) (Nat.mul_comm _ _)).trans (mulAssoc _ _ _)
    · have hs : a∈s := by
        cases h with
        | head => exact False.elim (e rfl)
        | tail _ hm => exact hm
      change Nat.pow p (if p=a then permCount p l+1 else permCount p l)*countPowProduct s (a::l)=a*(Nat.pow p (permCount p l)*countPowProduct s l)
      rw [if_neg e,ih hs]
      exact (mulAssoc _ _ _).symm.trans ((congrArg (·*countPowProduct s l) (Nat.mul_comm _ _)).trans (mulAssoc _ _ _))

theorem factorCountPowProduct (l : List Nat) : countPowProduct l.dedup l=prodNat l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change countPowProduct ((a::l).dedup) (a::l)=a*prodNat l
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]
      have hm : a∉l.dedup := fun ha=>h a ha rfl
      have zero := permCountZero a l (fun ha=>hm ((factorDedupMem a l).mpr ha))
      change Nat.pow a (if a=a then permCount a l+1 else permCount a l)*countPowProduct l.dedup (a::l)=a*prodNat l
      rw [if_pos rfl,zero,factorPowCountAbsent a l _ hm,ih]
      exact congrArg (·*prodNat l) (Nat.one_mul a)
    · rw [if_neg h]
      have hm : a∈l.dedup := by
        let : Decidable (a∈l.dedup) := factorsMemDec _ _
        apply Decidable.byContradiction
        intro no
        exact h (fun y hy e=>no (Eq.mpr (congrArg (fun t=>t∈l.dedup) e) hy))
      exact (factorPowCountPresent a l _ (factorDedupNodup _) hm).trans (congrArg (a*·) ih)

theorem factorPrimeSetPowerProduct (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (total : FactorPowerTotal) (unique : FactorJointUnique) (n : Nat) (hn : n≠0) :
    n=prodNat ((cleanPrimeFactorsList n).dedup.map (fun p=>Nat.pow p (Peanlib.FactorizationView.scalarFactor n p))) := by
  let l := cleanPrimeFactorsList n
  have maps : l.dedup.map (fun p=>Nat.pow p (permCount p l))=l.dedup.map (fun p=>Nat.pow p (Peanlib.FactorizationView.scalarFactor n p)) :=
    factorMapNatCongr _ _ _ (fun p hp=>congrArg (Nat.pow p) (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique n p))
  exact (cleanFactorsProductValue app product n hn).symm.trans ((factorCountPowProduct l).symm.trans (congrArg prodNat maps))
theorem factorPmapMapValue (P : Nat→Prop) (l : List Nat) (H : ∀ p∈l,P p) (f : Nat→Nat) :
    (l.pmap (fun p h=> (⟨p,h⟩ : Subtype P)) H).map (fun p=>f p.val)=l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact congrArg (List.cons (f a)) (ih (fun p hp=>H p (List.Mem.tail _ hp)))

theorem factorMapAttachValue (l : List Nat) (f : Nat→Nat) : l.attach.map (fun p=>f p.val)=l.map f :=
  factorPmapMapValue (fun p=>p∈l) l (fun _=>id) f
end Peanlib.ScopeListSum
