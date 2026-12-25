namespace Peanlib.ScopeListSum

abbrev CleanNatPrime := Peanlib.MathlibView.prime
abbrev SqPowerGraph (n k z : Nat) := Peanlib.Compare.nTrace (fun _ x=>x*n) k z
abbrev SqPowerTotal := ∀ n k : Nat,NEx (SqPowerGraph n k)
abbrev SqPrimeLaw := ∀ p : Nat,SqPrimeGraph p→SqPSF p
abbrev SqProductLaw := ∀ a b : Nat,NPair (SqPSF (a*b)→NPair (Peanlib.Compare.nCop a b) (NPair (SqPSF a) (SqPSF b)))
  (NPair (Peanlib.Compare.nCop a b) (NPair (SqPSF a) (SqPSF b))→SqPSF (a*b))
abbrev SqPowerLaw := ∀ n k z : Nat,n≠1→k≠0→SqPowerGraph n k z→
  NPair (SqPSF z→NPair (SqPSF n) (k=1)) (NPair (SqPSF n) (k=1)→SqPSF z)
abbrev SqBoundedNonunitLaw := ∀ n m : Nat,NLt 1 m→DvdGraphPA (m*m) n→
  NEx (fun p=>NPair (SqPrimeGraph p) (NPair (DvdGraphPA (p*p) n) (NLe p m)))

theorem sqPrimeGraphValue (p : Nat) (h:CleanNatPrime p) : SqPrimeGraph p :=
  (Peanlib.Compare.nPrimeIff p).mpr ((Peanlib.MathlibView.primeIff p).mpr h)

theorem sqPrimeGraphRead (p : Nat) (h:SqPrimeGraph p) : CleanNatPrime p :=
  (Peanlib.MathlibView.primeIff p).mp ((Peanlib.Compare.nPrimeIff p).mp h)

theorem sqPrimeLower (p : Nat) (h:SqPrimeGraph p) : 1<p :=
  ((Peanlib.Compare.nPrimeIff p).mp h).1

theorem sqPrimeSquarefree (laws : SqLaws) (primeLaw : SqPrimeLaw) (p : Nat) (hp:CleanNatPrime p) :
    cleanSquarefree p := (sqPSFIff laws p).mp (primeLaw p (sqPrimeGraphValue p hp))

theorem sqSquarefreePrimeSquares (laws : SqLaws) (n : Nat) :
    cleanSquarefree n ↔ ∀ p : Nat,CleanNatPrime p→¬ p*p∣n := by
  constructor
  · intro h p hp hd
    exact ((sqPSFIff laws n).mpr h) p (sqPrimeGraphValue p hp) (dvdGraphPA hd)
  · intro h
    apply (sqPSFIff laws n).mp
    intro p pp hd
    exact h p (sqPrimeGraphRead p pp) (sqDvdValue hd)

theorem sqProductValue (laws : SqLaws) (product : SqProductLaw) (a b : Nat) :
    cleanSquarefree (a*b) ↔ Nat.Coprime a b ∧ cleanSquarefree a ∧ cleanSquarefree b := by
  constructor
  · intro h
    let : Decidable (cleanSquarefree a) := cleanSquarefreeDec a
    let : Decidable (cleanSquarefree b) := cleanSquarefreeDec b
    apply Decidable.byContradiction
    intro bad
    apply product a b
    intro forward reverse
    apply forward ((sqPSFIff laws (a*b)).mpr h)
    intro cop both
    apply both
    intro sa sb
    exact bad ⟨(Peanlib.Compare.nCoprimeIff a b).mp cop,(sqPSFIff laws a).mp sa,(sqPSFIff laws b).mp sb⟩
  · intro ⟨cop,sa,sb⟩
    let : Decidable (cleanSquarefree (a*b)) := cleanSquarefreeDec _
    apply Decidable.byContradiction
    intro bad
    apply product a b
    intro forward reverse
    exact bad ((sqPSFIff laws (a*b)).mp (reverse (fun reject=>reject ((Peanlib.Compare.nCoprimeIff a b).mpr cop)
      (fun reject'=>reject' ((sqPSFIff laws a).mpr sa) ((sqPSFIff laws b).mpr sb)))))

theorem sqPowerValue (laws : SqLaws) (total : SqPowerTotal) (power : SqPowerLaw)
    (n k : Nat) (hn:n≠1) (hk:k≠0) :
    cleanSquarefree (Nat.pow n k) ↔ cleanSquarefree n ∧ k=1 := by
  have relation := power n k (Nat.pow n k) hn hk ((Peanlib.Compare.nPowerIff total _ _ _).mpr rfl)
  constructor
  · intro h
    let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
    apply Decidable.byContradiction
    intro bad
    apply relation
    intro forward reverse
    apply forward ((sqPSFIff laws _).mpr h)
    intro sf e
    exact bad ⟨(sqPSFIff laws n).mp sf,e⟩
  · intro ⟨sf,e⟩
    let : Decidable (cleanSquarefree (Nat.pow n k)) := cleanSquarefreeDec _
    apply Decidable.byContradiction
    intro bad
    apply relation
    intro forward reverse
    exact bad ((sqPSFIff laws _).mp (reverse (fun reject=>reject ((sqPSFIff laws n).mpr sf) e)))

theorem sqPowOne (p : Nat) : Nat.pow p 1=p := Nat.one_mul p

theorem sqPrimePowPrime (laws : SqLaws) (primeLaw : SqPrimeLaw) (powerTotal : SqPowerTotal)
    (powerLaw : SqPowerLaw) (mulLaw : PrimeMulPALaw) (n : Nat) :
    cleanSquarefree n ∧ CleanPrimePow n ↔ CleanNatPrime n := by
  constructor
  · intro ⟨sf,p,k,hp,hk,e⟩
    have prime : CleanNatPrime p := genericToFactorPrime p hp
    have pGraph := sqPrimeGraphValue p prime
    have pNe : p≠1 := Nat.ne_of_gt (sqPrimeLower p pGraph)
    have k1 : k=1 := ((sqPowerValue laws powerTotal powerLaw p k pNe (Nat.ne_of_gt hk)).mp
      (Eq.mpr (congrArg cleanSquarefree e) sf)).2
    have en : p=n := (sqPowOne p).symm.trans ((congrArg (Nat.pow p) k1).symm.trans e)
    exact Eq.mp (congrArg CleanNatPrime en) prime
  · intro hp
    have fprime : factorPrime n := hp
    exact ⟨sqPrimeSquarefree laws primeLaw n hp,n,1,factorToGenericPrime mulLaw n fprime,Nat.zero_lt_succ _,sqPowOne n⟩

theorem cleanMinFacPrimeGo (p k fuel : Nat) (h:minFacMeasure p k<fuel) (hp:SqPrimeGraph p) (hk:1<k) :
    WellFounded.Nat.fix.go (minFacMeasure p) (cleanMinFacStep p) fuel k h=p := by
  induction fuel generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    change (if h0:p<k*k then p else
      @dite Nat (k∣p) (cleanDvdDec k p) (fun _=>k)
        (fun _=>WellFounded.Nat.fix.go (minFacMeasure p) (cleanMinFacStep p) fuel (k+2)
          (Nat.lt_of_lt_of_le (minFacMeasureDecrease p k h0) (Nat.le_of_lt_succ h))))=p
    by_cases small:p<k*k
    · rw [dif_pos small]
    · rw [dif_neg small]
      let : Decidable (k∣p) := cleanDvdDec k p
      by_cases hd:k∣p
      · rw [dif_pos hd]
        apply Decidable.byContradiction
        intro bad
        apply hp
        intro lb rest
        exact bad (rest k (dvdGraphPA hd) (Nat.ne_of_gt hk))
      · rw [dif_neg hd]
        exact ih (k+2) _ (Nat.lt_of_lt_of_le hk (Nat.le_add_right k 2))

theorem cleanMinFacPrimeValue (p : Nat) (hp:SqPrimeGraph p) : cleanMinFac p=p := by
  unfold cleanMinFac
  let : Decidable (2∣p) := cleanDvdDec 2 p
  by_cases h:2∣p
  · rw [if_pos h]
    apply Decidable.byContradiction
    intro bad
    apply hp
    intro lb rest
    exact bad (rest 2 (dvdGraphPA h) (Nat.ne_of_gt (Nat.lt_succ_self 1)))
  · rw [if_neg h]
    unfold cleanMinFacAux WellFounded.Nat.fix
    exact cleanMinFacPrimeGo p 3 _ _ hp (Nat.succ_lt_succ (Nat.zero_lt_succ 1))

theorem primeCardFromPrime (laws : SqLaws) (p : Nat) (hp:CleanNatPrime p) : primeCard p=1 := by
  have graph := sqPrimeGraphValue p hp
  have min := cleanMinFacPrimeValue p graph
  have nonzero : 0<p := Nat.lt_trans (Nat.zero_lt_succ _) (sqPrimeLower p graph)
  have selfDvd : p∣p := ⟨1,(Nat.mul_one _).symm⟩
  have eq := laws.quot p p (p/p) (dvdGraphPA selfDvd) (quotGraphPA p p)
  have div : p/p=1 := Nat.eq_of_mul_eq_mul_left nonzero (eq.trans (Nat.mul_one p).symm)
  have hBig := sqPrimeLower p graph
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hBig)
  | succ p =>
    cases p with
    | zero => exact False.elim (Nat.lt_irrefl _ hBig)
    | succ p =>
      unfold primeCard
      rw [cleanFactorsTwoStep p,min,div,cleanFactorsOne]
      rfl

theorem moebiusPrimeValue (laws : SqLaws) (primeLaw : SqPrimeLaw) (p : Nat) (hp:CleanNatPrime p) :
    cleanMoebius p=-1 :=
  (moebiusOfSquarefree laws p (sqPrimeSquarefree laws primeLaw p hp)).trans
    ((congrArg (Int.pow (-1)) (primeCardFromPrime laws p hp)).trans rfl)

theorem moebiusPrimePowValue (laws : SqLaws) (primeLaw : SqPrimeLaw) (total : SqPowerTotal)
    (power : SqPowerLaw) (p k : Nat) (hp:CleanNatPrime p) (hk:k≠0) :
    cleanMoebius (Nat.pow p k)=(if k=1 then -1 else 0) := by
  by_cases h:k=1
  · subst k
    rw [if_pos rfl]
    exact (congrArg cleanMoebius (sqPowOne p)).trans (moebiusPrimeValue laws primeLaw p hp)
  · rw [if_neg h]
    have pn := Nat.ne_of_gt (sqPrimeLower p (sqPrimeGraphValue p hp))
    exact moebiusZeroOfNot laws _ (fun sf=>h ((sqPowerValue laws total power p k pn hk).mp sf).2)

theorem moebiusPrimePowNotPrime (laws : SqLaws) (primeLaw : SqPrimeLaw) (total : SqPowerTotal)
    (power : SqPowerLaw) (n : Nat) (hn:CleanPrimePow n) (notPrime:¬CleanNatPrime n) :
    cleanMoebius n=0 := by
  obtain ⟨p,k,hp,hk,e⟩ := hn
  have prime : CleanNatPrime p := genericToFactorPrime p hp
  have ne : k≠1 := fun h=>notPrime (Eq.mp (congrArg CleanNatPrime ((sqPowOne p).symm.trans ((congrArg (Nat.pow p) h).symm.trans e))) prime)
  exact (congrArg cleanMoebius e).symm.trans ((moebiusPrimePowValue laws primeLaw total power p k prime (Nat.ne_of_gt hk)).trans (if_neg ne))

end Peanlib.ScopeListSum
