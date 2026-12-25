namespace Peanlib.ScopeListSum

theorem factorMulShuffle (a b c d : Nat) : (a*b)*(c*d)=(a*c)*(b*d) :=
  (mulAssoc a b (c*d)).trans ((congrArg (a*·) ((mulAssoc b c d).symm.trans ((congrArg (·*d) (Nat.mul_comm b c)).trans (mulAssoc c b d)))).trans (mulAssoc a c (b*d)).symm)

theorem factorPowMulEq (a b k : Nat) : Nat.pow (a*b) k=Nat.pow a k*Nat.pow b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Nat.pow (a*b) k*(a*b)=(Nat.pow a k*a)*(Nat.pow b k*b)
    exact (congrArg (·*(a*b)) ih).trans (factorMulShuffle _ _ _ _)

theorem factorPowListProduct (l : List Nat) (k : Nat) : Nat.pow (prodNat (l.map id)) k=prodNat (l.map (fun p=>Nat.pow p k)) := by
  induction l with
  | nil => induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (·*1) ih).trans (Nat.mul_one _)
  | cons a l ih =>
    change Nat.pow (a*prodNat (l.map id)) k=Nat.pow a k*prodNat (l.map (fun p=>Nat.pow p k))
    exact (factorPowMulEq _ _ _).trans (congrArg (Nat.pow a k*·) ih)

theorem factorPermCountLen (p : Nat) (l : List Nat) : permCount p l≤l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    change (if p=a then permCount p l+1 else permCount p l)≤l.length+1
    by_cases e : p=a
    · rw [if_pos e]; exact Nat.succ_le_succ ih
    · rw [if_neg e]; exact Nat.le_trans ih (Nat.le_succ _)

theorem factorLengthPlusOneLeProd (l : List Nat) (h : ∀ p∈l,2≤p) : l.length+1≤prodNat l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    change l.length+1+1≤a*prodNat l
    have hi := ih (fun p hp=>h p (List.Mem.tail _ hp))
    have h2 := Nat.mul_le_mul_right (l.length+1) (h a (List.Mem.head _))
    have hh := Nat.mul_le_mul_left a hi
    have hl : l.length+1+1≤2*(l.length+1) := by
      rw [Nat.two_mul]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _
    exact Nat.le_trans hl (Nat.le_trans h2 hh)

theorem factorPowDvdLe {a b : Nat} (p : Nat) (h : a≤b) : Nat.pow p a∣Nat.pow p b := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  refine ⟨Nat.pow p k,?_⟩
  rw [← e]
  clear e h b
  induction k with
  | zero => exact (Nat.mul_one _).symm
  | succ k ih =>
    change Nat.pow p (a+k)*p=Nat.pow p a*(Nat.pow p k*p)
    exact (congrArg (·*p) ih).trans (mulAssoc _ _ _)

theorem factorProductPointDvd (l : List Nat) (f g : Nat→Nat) (h : ∀ p∈l,f p∣g p) : prodNat (l.map f)∣prodNat (l.map g) := by
  induction l with
  | nil => exact ⟨1,rfl⟩
  | cons p l ih =>
    obtain ⟨a,e⟩ := h p (List.Mem.head _)
    obtain ⟨b,eq⟩ := ih (fun q hq=>h q (List.Mem.tail _ hq))
    exact ⟨a*b,(congrArg₂ Nat.mul e eq).trans (factorMulShuffle _ _ _ _)⟩

theorem factorPrimeSetPowDvdValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (n : Nat) (hn : n≠0) : n∣Nat.pow (prodNat ((cleanPrimeFactorsList n).dedup.map id)) n := by
  let l := cleanPrimeFactorsList n
  have hL : l.length+1≤prodNat l := factorLengthPlusOneLeProd l (fun p hp=>factorPrimeLower _ (factorPrimeAtMember base evenLaw advance terminal leastPrime hp))
  have hL' : l.length≤n := Nat.le_trans (Nat.le_succ _) (Eq.mp (congrArg (fun t=>l.length+1≤t) (cleanFactorsProductValue app product n hn)) hL)
  have d := factorProductPointDvd l.dedup (fun p=>Nat.pow p (permCount p l)) (fun p=>Nat.pow p n) (fun p _=>factorPowDvdLe p (Nat.le_trans (factorPermCountLen p l) hL'))
  exact Eq.mp (congrArg₂ (fun a b=>a∣b) ((factorCountPowProduct l).trans (cleanFactorsProductValue app product n hn)) (factorPowListProduct l.dedup n).symm) d

theorem factorPowDvdBase {a b : Nat} (h : a∣b) (k : Nat) : Nat.pow a k∣Nat.pow b k := by
  obtain ⟨q,e⟩ := h
  exact ⟨Nat.pow q k,(congrArg (fun t=>Nat.pow t k) e).trans (factorPowMulEq _ _ _)⟩

theorem factorMemAppendSplit (l r : List Nat) (p : Nat) (h : p∈l++r) : p∈l ∨ p∈r := by
  induction l with
  | nil => exact Or.inr h
  | cons a l ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h =>
      cases ih h with
      | inl e => exact Or.inl (List.Mem.tail _ e)
      | inr e => exact Or.inr e

-- For arbitrary positive k, prime factors divide k^i only if they divide k.
theorem factorPowPrimeDvd (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (p k : Nat) (hp : factorPrime p) (hk : k≠0) (i : Nat) (hd : p∣Nat.pow k i) : p∣k := by
  induction i with
  | zero =>
    have mem := factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs (fun h=>Nat.noConfusion h : (1:Nat)≠0) hp hd
    rw [cleanFactorsOne] at mem
    cases mem
  | succ i ih =>
    let l := cleanPrimeFactorsList (Nat.pow k i)
    let r := cleanPrimeFactorsList k
    have ki0 : Nat.pow k i≠0 := Nat.ne_of_gt (Nat.pow_pos (Nat.zero_lt_of_ne_zero hk))
    have e : prodNat (l++r)=Nat.pow k (i+1) := (prodAppendClean _ _).trans (congrArg₂ Nat.mul (cleanFactorsProductValue app product _ ki0) (cleanFactorsProductValue app product k hk))
    have hd' : p∣prodNat (l++r) := Eq.mpr (congrArg (fun a=>p∣a) e) hd
    have hm := primeProductOccurrenceValue app occurs (l++r) p hp hd' (fun x hx=>by
      have hx' := factorMemAppendSplit l r x hx
      cases hx' with
      | inl e => exact factorPrimeAtMember base evenLaw advance terminal leastPrime e
      | inr e => exact factorPrimeAtMember base evenLaw advance terminal leastPrime e)
    cases factorMemAppendSplit l r p hm with
    | inl hm => exact ih (factorMemberDvdValue app product member hm)
    | inr hm => exact factorMemberDvdValue app product member hm

theorem factorPowDvdSelfForward (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (n k p : Nat) (hk : k≠0) (h : n∣Nat.pow k n) (hp : p∈(cleanPrimeFactorsList n).dedup) : p∈(cleanPrimeFactorsList k).dedup := by
  have hm := (factorDedupMem p _).mp hp
  have dp := factorMemberDvdValue app product member hm
  have pp := factorPrimeAtMember base evenLaw advance terminal leastPrime hm
  have dk := factorPowPrimeDvd app product member base evenLaw advance terminal leastPrime occurs p k pp hk n (primeSetDvdTrans dp h)
  exact (factorDedupMem p _).mpr (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs hk pp dk)

theorem factorPowDvdSelfBackward (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (n k : Nat) (hn : n≠0) (h : ∀ {p:Nat},p∈(cleanPrimeFactorsList n).dedup→p∈(cleanPrimeFactorsList k).dedup) : n∣Nat.pow k n :=
  primeSetDvdTrans (factorPrimeSetPowDvdValue app product base evenLaw advance terminal leastPrime n hn) (factorPowDvdBase (primeSetProductBackward app product n k h) n)
end Peanlib.ScopeListSum
