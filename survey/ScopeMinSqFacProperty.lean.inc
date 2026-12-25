namespace Peanlib.ScopeListSum

abbrev PrimeSmallLaw := ∀ n k : Nat,
  (∀ p : Nat,SqPrimeGraph p→DvdGraphPA p n→NLe k p)→SqSmall n k

def SqMinGraph (n : Nat) : Option Nat→Prop
  | none => SqPSF n
  | some d => SqPrimeGraph d ∧ DvdGraphPA (d*d) n ∧
      ∀ p : Nat,SqPrimeGraph p→DvdGraphPA (p*p) n→NLe d p

def CleanMinSqProp (n : Nat) : Option Nat→Prop
  | none => cleanSquarefree n
  | some d => CleanNatPrime d ∧ d*d∣n ∧ ∀ p : Nat,CleanNatPrime p→p*p∣n→d≤p

theorem sqMinPropIff (laws : SqLaws) (n : Nat) (o : Option Nat) : SqMinGraph n o ↔ CleanMinSqProp n o := by
  cases o with
  | none => exact sqPSFIff laws n
  | some d =>
    constructor
    · intro ⟨prime,dvd,least⟩
      exact ⟨sqPrimeGraphRead d prime,sqDvdValue dvd,fun p hp hd=>(nLeIff _ _).mp (least p (sqPrimeGraphValue p hp) (dvdGraphPA hd))⟩
    · intro ⟨prime,dvd,least⟩
      exact ⟨sqPrimeGraphValue d prime,dvdGraphPA dvd,fun p hp hd=>(nLeIff _ _).mpr (least p (sqPrimeGraphRead p hp) (sqDvdValue hd))⟩

theorem sqMinStrip (laws : SqLaws) (n k q : Nat) (prime : SqPrimeGraph k) (eq:k*q=n) (h:¬ k∣q)
    (o : Option Nat) (prop : SqMinGraph q o) : SqMinGraph n o := by
  cases o with
  | none => exact (sqStripIff laws n k q prime eq h).mpr prop
  | some d =>
    obtain ⟨pp,dp,least⟩ := prop
    refine ⟨pp,dvdGraphPA (sqDvdTrans (sqDvdValue dp) ⟨k,eq.symm.trans (Nat.mul_comm _ _)⟩),?_⟩
    intro p hp hd
    exact least p hp (laws.strip n k q p prime hp eq (fun e=>h (sqDvdValue e)) hd)

theorem sqMinRepeat (n k q : Nat) (prime : SqPrimeGraph k) (eq:k*q=n) (h:k∣q)
    (small:SqSmall n k) : SqMinGraph n (some k) := by
  obtain ⟨x,e⟩ := h
  have d : k*k∣n := ⟨x,eq.symm.trans ((congrArg (k*·) e).trans (mulAssoc _ _ _).symm)⟩
  refine ⟨prime,dvdGraphPA d,?_⟩
  intro p pp pd
  apply (nLeIff _ _).mpr
  apply Nat.le_of_not_gt
  intro bound
  have pdvd : p∣n := sqDvdTrans ⟨p,rfl⟩ (sqDvdValue pd)
  exact small p ((nLtIff _ _).mpr (sqPrimeLower p pp)) ((nLtIff _ _).mpr bound) (dvdGraphPA pdvd)

theorem sqSmallTwo (n : Nat) : SqSmall n 2 := by
  intro d h1 h2 dvd
  exact Nat.not_lt_of_ge ((nLtIff _ _).mp h1) ((nLtIff _ _).mp h2)

theorem sqMinGoCorrect (laws : SqLaws) (fuel n k : Nat)
    (h : sqSearchMeasure ⟨n,k⟩<fuel) (hn:n≠0) (hk:2<k) (odd:SqOdd k) (small:SqSmall n k) :
    SqMinGraph n (WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨n,k⟩ h) := by
  induction fuel generalizing n k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    change SqMinGraph n (if h0:n<k*k then none else
      @dite (Option Nat) (k∣n) (cleanDvdDec k n)
        (fun _=>let t:=n/k
          @dite (Option Nat) (k∣t) (cleanDvdDec k t) (fun _=>some k)
            (fun _=>WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨t,k+2⟩
              (Nat.lt_of_lt_of_le (sqSearchMeasureDecrease n k h0) (Nat.le_of_lt_succ h))))
        (fun _=>WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨n,k+2⟩
          (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h0) (Nat.le_of_lt_succ h))))
    by_cases smallN:n<k*k
    · rw [dif_pos smallN]
      exact laws.stop n k hn ((nLtIff _ _).mpr smallN) small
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
          exact sqMinRepeat n k q prime e kq small
        · rw [dif_neg kq]
          have qDvd : q∣n := ⟨k,e.symm.trans (Nat.mul_comm _ _)⟩
          have nextSmall := laws.promote q k ((nLtIff _ _).mpr hk) odd
            (laws.transfer k n q (dvdGraphPA qDvd) small) (fun h=>kq (sqDvdValue h))
          exact sqMinStrip laws n k q prime e kq _
            (ih q (k+2) _ qnz hk2 (sqOddNext odd) nextSmall)
      · rw [dif_neg kn]
        exact ih n (k+2) _ hn hk2 (sqOddNext odd) (laws.promote n k ((nLtIff _ _).mpr hk) odd small (fun h=>kn (sqDvdValue h)))

theorem sqMinAuxCorrect (laws : SqLaws) (n k : Nat) (hn:n≠0) (hk:2<k) (odd:SqOdd k) (small:SqSmall n k) :
    SqMinGraph n (cleanMinSqFacAux n k) := by
  unfold cleanMinSqFacAux WellFounded.Nat.fix
  exact sqMinGoCorrect laws _ n k _ hn hk odd small

theorem sqMinCorrect (laws : SqLaws) (n : Nat) : SqMinGraph n (cleanMinSqFac n) := by
  by_cases hn:n=0
  · subst n
    change SqMinGraph 0 (some 2)
    exact ⟨laws.two,dvdGraphPA ⟨0,rfl⟩,fun p pp _=>(nLeIff _ _).mpr (sqPrimeLower p pp)⟩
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
        exact sqMinRepeat n 2 q laws.two e hq (sqSmallTwo n)
      · rw [if_neg hq]
        exact sqMinStrip laws n 2 q laws.two e hq _
          (sqMinAuxCorrect laws q 3 qnz (Nat.lt_succ_self 2) sqOddThree (laws.start q (fun h=>hq (sqDvdValue h))))
    · rw [if_neg h]
      exact sqMinAuxCorrect laws n 3 hn (Nat.lt_succ_self 2) sqOddThree (laws.start n (fun e=>h (sqDvdValue e)))

theorem minSqPropValue (laws : SqLaws) (n : Nat) : CleanMinSqProp n (cleanMinSqFac n) :=
  (sqMinPropIff laws n _).mp (sqMinCorrect laws n)

theorem minSqPrimeValue (laws : SqLaws) (n d : Nat) (h:cleanMinSqFac n=some d) : CleanNatPrime d :=
  (Eq.mp (congrArg (CleanMinSqProp n) h) (minSqPropValue laws n)).1

theorem minSqDvdValue (laws : SqLaws) (n d : Nat) (h:cleanMinSqFac n=some d) : d*d∣n :=
  (Eq.mp (congrArg (CleanMinSqProp n) h) (minSqPropValue laws n)).2.1

theorem minSqLeValue (laws : SqLaws) (bounded : SqBoundedNonunitLaw) (n d m : Nat) (h:cleanMinSqFac n=some d)
    (hm:2≤m) (hd:m*m∣n) : d≤m := by
  apply Decidable.byContradiction
  intro bad
  apply bounded n m ((nLtIff _ _).mpr hm) (dvdGraphPA hd)
  intro p pair
  apply pair
  intro pp rest
  apply rest
  intro pd le
  have minimal := (Eq.mp (congrArg (CleanMinSqProp n) h) (minSqPropValue laws n)).2.2
  exact bad (Nat.le_trans (minimal p (sqPrimeGraphRead p pp) (sqDvdValue pd)) ((nLeIff _ _).mp le))

theorem minSqPropDivValue (laws : SqLaws) (n k : Nat) (pk:CleanNatPrime k) (dk:k∣n) (dkk:¬k*k∣n)
    (o : Option Nat) (prop:CleanMinSqProp (n/k) o) : CleanMinSqProp n o := by
  have e := laws.quot k n (n/k) (dvdGraphPA dk) (quotGraphPA n k)
  have no : ¬ k∣n/k := by
    intro h
    obtain ⟨x,ex⟩ := h
    exact dkk ⟨x,e.symm.trans ((congrArg (k*·) ex).trans (mulAssoc _ _ _).symm)⟩
  exact (sqMinPropIff laws n o).mp (sqMinStrip laws n k (n/k) (sqPrimeGraphValue k pk) e no o
    ((sqMinPropIff laws (n/k) o).mpr prop))

theorem minSqAuxPropValue (laws : SqLaws) (primeSmall : PrimeSmallLaw) (n k : Nat)
    (hn:0<n) (i : Nat) (eq:k=2*i+3) (h:∀ p : Nat,CleanNatPrime p→p∣n→k≤p) :
    CleanMinSqProp n (cleanMinSqFacAux n k) := by
  have lower : 2<k := Eq.mpr (congrArg (Nat.lt 2) eq) (Nat.le_add_left 3 (2*i))
  have odd : SqOdd k := fun no=>no (i+1) (eq.trans (congrArg (·+1) (Nat.mul_succ 2 i).symm))
  have small := primeSmall n k (fun p pp pd=>(nLeIff _ _).mpr (h p (sqPrimeGraphRead p pp) (sqDvdValue pd)))
  exact (sqMinPropIff laws n _).mp (sqMinAuxCorrect laws n k (Nat.ne_of_gt hn) lower odd small)

end Peanlib.ScopeListSum
