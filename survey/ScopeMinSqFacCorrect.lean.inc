namespace Peanlib.ScopeListSum

abbrev SqPrimeGraph (p : Nat) := NPair (NLt 1 p) (∀ d : Nat,DvdGraphPA d p→d≠1→d=p)
abbrev SqQuotLaw := ∀ d n q : Nat,DvdGraphPA d n→QGraphPA n d q→d*q=n

theorem sqDvdValue {d n : Nat} (h : DvdGraphPA d n) : d∣n := by
  let : Decidable (d∣n) := cleanDvdDec d n
  apply Decidable.byContradiction
  intro bad
  apply h
  intro q e
  exact bad ⟨q,e.symm⟩

abbrev SqSmall (n k : Nat) := ∀ d : Nat,NLt 1 d→NLt d k→DvdGraphPA d n→False
abbrev SqPSF (n : Nat) := ∀ p : Nat,SqPrimeGraph p→DvdGraphPA (p*p) n→False
abbrev SqOdd (k : Nat) := NEx (fun t=>k=2*t+1)
abbrev SqCandidateLaw := ∀ n k : Nat,NLt 1 k→DvdGraphPA k n→SqSmall n k→SqPrimeGraph k
abbrev SqStartLaw := ∀ n : Nat,(DvdGraphPA 2 n→False)→SqSmall n 3
abbrev SqTransferLaw := ∀ k n q : Nat,DvdGraphPA q n→SqSmall n k→SqSmall q k
abbrev SqPromoteLaw := ∀ n k : Nat,NLt 2 k→SqOdd k→SqSmall n k→(DvdGraphPA k n→False)→SqSmall n (k+2)
abbrev SqStripLaw := ∀ n k q p : Nat,SqPrimeGraph k→SqPrimeGraph p→k*q=n→(DvdGraphPA k q→False)→
    DvdGraphPA (p*p) n→DvdGraphPA (p*p) q
abbrev SqStopLaw := ∀ n k : Nat,n≠0→NLt n (k*k)→SqSmall n k→SqPSF n
abbrev SqNonunitLaw := ∀ n x : Nat,x≠1→DvdGraphPA (x*x) n→NEx (fun p=>NPair (SqPrimeGraph p) (DvdGraphPA (p*p) n))
abbrev SqPrimeDvdLaw := ∀ p q : Nat,SqPrimeGraph p→SqPrimeGraph q→NPair (DvdGraphPA p q→p=q) (p=q→DvdGraphPA p q)

structure SqLaws where
  candidate : SqCandidateLaw
  start : SqStartLaw
  transfer : SqTransferLaw
  promote : SqPromoteLaw
  strip : SqStripLaw
  stop : SqStopLaw
  nonunit : SqNonunitLaw
  quot : SqQuotLaw
  two : SqPrimeGraph 2
  primeDvd : SqPrimeDvdLaw

theorem sqOddNext {k : Nat} (h:SqOdd k) : SqOdd (k+2) := by
  intro no
  apply h
  intro t e
  exact no (t+1) ((congrArg (·+2) e).trans ((Nat.add_right_comm (2*t) 1 2).trans (congrArg (·+1) (Nat.mul_succ 2 t).symm)))

theorem sqOddThree : SqOdd 3 := fun no=>no 1 rfl

theorem sqDvdTrans {a b c : Nat} (h:a∣b) (k:b∣c) : a∣c := by
  obtain ⟨x,e⟩ := h
  obtain ⟨y,f⟩ := k
  exact ⟨x*y,(f.trans (congrArg (·*y) e)).trans (mulAssoc _ _ _)⟩

theorem sqRepeatFalse (n k q : Nat) (prime : SqPrimeGraph k) (eq:k*q=n) (h:k∣q) :
    SqPSF n→False := by
  intro sf
  obtain ⟨x,e⟩ := h
  have d : k*k∣n := ⟨x,eq.symm.trans ((congrArg (k*·) e).trans (mulAssoc _ _ _).symm)⟩
  exact sf k prime (dvdGraphPA d)

theorem sqZeroFalse (laws : SqLaws) : SqPSF 0→False := fun sf=>
  sf 2 laws.two (dvdGraphPA ⟨0,(Nat.mul_zero 4).symm⟩)

theorem sqStripIff (laws : SqLaws) (n k q : Nat) (prime : SqPrimeGraph k) (e:k*q=n)
    (h:¬ k∣q) : SqPSF n ↔ SqPSF q := by
  constructor
  · intro sf p pp hd
    exact sf p pp (dvdGraphPA (sqDvdTrans (sqDvdValue hd) ⟨k,e.symm.trans (Nat.mul_comm _ _)⟩))
  · intro sf p pp hd
    exact sf p pp (laws.strip n k q p prime pp e (fun x=>h (sqDvdValue x)) hd)

theorem sqPSFIff (laws : SqLaws) (n : Nat) : SqPSF n ↔ cleanSquarefree n := by
  constructor
  · intro sf x dx
    apply (factorUnitOne x).mpr
    apply Decidable.byContradiction
    intro bad
    apply laws.nonunit n x bad (dvdGraphPA dx)
    intro p pair
    apply pair
    exact fun pp d=>sf p pp d
  · intro sf p pp dp
    have one := (factorUnitOne p).mp (sf p (sqDvdValue dp))
    apply pp
    intro bound _
    exact Nat.ne_of_lt ((nLtIff _ _).mp bound) one.symm

theorem sqSearchGoCorrect (laws : SqLaws) (fuel n k : Nat)
    (h : sqSearchMeasure ⟨n,k⟩<fuel) (hn:n≠0) (hk:2<k) (odd:SqOdd k) (small:SqSmall n k) :
    WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨n,k⟩ h=none ↔ SqPSF n := by
  induction fuel generalizing n k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    change ((if h0:n<k*k then none else
      @dite (Option Nat) (k∣n) (cleanDvdDec k n)
        (fun _=>let t:=n/k
          @dite (Option Nat) (k∣t) (cleanDvdDec k t) (fun _=>some k)
            (fun _=>WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨t,k+2⟩
              (Nat.lt_of_lt_of_le (sqSearchMeasureDecrease n k h0) (Nat.le_of_lt_succ h))))
        (fun _=>WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨n,k+2⟩
          (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h0) (Nat.le_of_lt_succ h))))=none)↔SqPSF n
    by_cases smallN:n<k*k
    · rw [dif_pos smallN]
      exact ⟨fun _=>laws.stop n k hn ((nLtIff _ _).mpr smallN) small,fun _=>rfl⟩
    · rw [dif_neg smallN]
      let : Decidable (k∣n) := cleanDvdDec k n
      have hk2 : 2<k+2 := Nat.lt_of_lt_of_le hk (Nat.le_add_right k 2)
      by_cases kn:k∣n
      · rw [dif_pos kn]
        let q := n/k
        have e : k*q=n := laws.quot k n q (dvdGraphPA kn) (quotGraphPA n k)
        have prime := laws.candidate n k ((nLtIff _ _).mpr (Nat.lt_trans (Nat.lt_succ_self 1) hk)) (dvdGraphPA kn) small
        have qnz : q≠0 := fun hq=>hn (e.symm.trans ((congrArg (k*·) hq).trans (Nat.mul_zero k)))
        let : Decidable (k∣q) := cleanDvdDec k q
        by_cases kq:k∣q
        · rw [dif_pos kq]
          exact ⟨fun h=>False.elim (by cases h),fun sf=>False.elim (sqRepeatFalse n k q prime e kq sf)⟩
        · rw [dif_neg kq]
          have qDvd : q∣n := ⟨k,e.symm.trans (Nat.mul_comm _ _)⟩
          have nextSmall := laws.promote q k ((nLtIff _ _).mpr hk) odd
            (laws.transfer k n q (dvdGraphPA qDvd) small) (fun h=>kq (sqDvdValue h))
          exact (ih q (k+2) _ qnz hk2 (sqOddNext odd) nextSmall).trans (sqStripIff laws n k q prime e kq).symm
      · rw [dif_neg kn]
        exact ih n (k+2) _ hn hk2 (sqOddNext odd) (laws.promote n k ((nLtIff _ _).mpr hk) odd small (fun h=>kn (sqDvdValue h)))

theorem sqSearchAuxCorrect (laws : SqLaws) (n k : Nat) (hn:n≠0) (hk:2<k) (odd:SqOdd k) (small:SqSmall n k) :
    cleanMinSqFacAux n k=none ↔ SqPSF n := by
  unfold cleanMinSqFacAux WellFounded.Nat.fix
  exact sqSearchGoCorrect laws _ n k _ hn hk odd small

theorem sqSearchCorrect (laws : SqLaws) (n : Nat) : cleanMinSqFac n=none ↔ SqPSF n := by
  by_cases hn:n=0
  · subst n
    exact ⟨fun h=>False.elim (by cases h),fun sf=>False.elim (sqZeroFalse laws sf)⟩
  · unfold cleanMinSqFac
    let : Decidable (2∣n) := cleanDvdDec 2 n
    by_cases h:2∣n
    · rw [if_pos h]
      let q := n/2
      have e : 2*q=n := laws.quot 2 n q (dvdGraphPA h) (quotGraphPA n 2)
      have qnz : q≠0 := fun nz=>hn (e.symm.trans ((congrArg (2*·) nz).trans (Nat.mul_zero 2)))
      let : Decidable (2∣q) := cleanDvdDec 2 q
      by_cases hq:2∣q
      · rw [if_pos hq]
        exact ⟨fun h=>False.elim (by cases h),fun sf=>False.elim (sqRepeatFalse n 2 q laws.two e hq sf)⟩
      · rw [if_neg hq]
        exact (sqSearchAuxCorrect laws q 3 qnz (Nat.lt_succ_self 2) sqOddThree (laws.start q (fun h=>hq (sqDvdValue h)))).trans
          (sqStripIff laws n 2 q laws.two e hq).symm
    · rw [if_neg h]
      exact sqSearchAuxCorrect laws n 3 hn (Nat.lt_succ_self 2) sqOddThree (laws.start n (fun e=>h (sqDvdValue e)))

end Peanlib.ScopeListSum
