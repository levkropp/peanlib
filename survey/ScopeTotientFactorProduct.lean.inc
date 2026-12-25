namespace Peanlib.ScopeListSum

abbrev PhiProductGraph (n z : Nat) := Peanlib.Compare.nCount n n z
abbrev PhiProductTotal := ∀ n : Nat,NEx (PhiProductGraph n)
abbrev PhiProductPrime (n : Nat) := ((Peanlib.Compare.nle 2 n → (∀ d : Nat, Peanlib.Compare.nDvd d n → (d=1→False)→d=n)→False)→False)
abbrev PhiProductSub (n k z : Nat) := (((Peanlib.Compare.nle k n→k+z=n)→(Peanlib.Compare.nle n k→z=0)→False)→False)
abbrev PhiProductOld := ∀ p n : Nat,PhiProductPrime p→Peanlib.Compare.nDvd p n→∀ y x : Nat,PhiProductGraph (p*n) y→PhiProductGraph n x→y=p*x
abbrev PhiProductNew := ∀ p n : Nat,PhiProductPrime p→(Peanlib.Compare.nDvd p n→False)→∀ y r x : Nat,PhiProductGraph (p*n) y→PhiProductSub p 1 r→PhiProductGraph n x→y=r*x
abbrev PhiProductOne := ∀ x : Nat,PhiProductGraph 1 x→x=1
abbrev PhiProductZero := ∀ x : Nat,PhiProductGraph 0 x→x=0
abbrev cleanPhiProd := Peanlib.Compare.phiNat

theorem phiProductOldValue (total : PhiProductTotal) (old : PhiProductOld) (p n : Nat) (hp : factorPrime p) (hd : p∣n) : cleanPhiProd (p*n)=p*cleanPhiProd n :=
  old p n ((Peanlib.Compare.nPrimeIff p).mpr ((Peanlib.MathlibView.primeIff p).mpr hp)) ((Peanlib.Compare.nDvdIff p n).mpr hd) _ _
    ((Peanlib.Compare.nTotientIff total (p*n) _).mpr rfl) ((Peanlib.Compare.nTotientIff total n _).mpr rfl)

theorem phiProductNewValue (total : PhiProductTotal) (new : PhiProductNew) (p n : Nat) (hp : factorPrime p) (hd : ¬p∣n) : cleanPhiProd (p*n)=(p-1)*cleanPhiProd n :=
  new p n ((Peanlib.Compare.nPrimeIff p).mpr ((Peanlib.MathlibView.primeIff p).mpr hp)) (fun h=>hd ((Peanlib.Compare.nDvdIff p n).mp h)) _ _ _
    ((Peanlib.Compare.nTotientIff total (p*n) _).mpr rfl) ((Peanlib.Compare.nsubIff p 1 _).mpr rfl) ((Peanlib.Compare.nTotientIff total n _).mpr rfl)

abbrev phiTerm (p e : Nat) := Nat.pow p (e-1)*(p-1)
abbrev phiTermProduct (s l : List Nat) := prodNat (s.map (fun p=>phiTerm p (permCount p l)))

theorem phiTermSucc (p e : Nat) (h : 0<e) : phiTerm p (e+1)=p*phiTerm p e := by
  cases e with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ e =>
    change (Nat.pow p e*p)*(p-1)=p*(Nat.pow p e*(p-1))
    exact (congrArg (·*(p-1)) (Nat.mul_comm _ _)).trans (mulAssoc _ _ _)

theorem phiTermCountAbsent (a : Nat) (l s : List Nat) (h : a∉s) : phiTermProduct s (a::l)=phiTermProduct s l := by
  apply congrArg prodNat
  apply factorMapNatCongr
  intro p hp
  have ne : p≠a := fun eq=>h (Eq.mp (congrArg (fun t=>t∈s) eq) hp)
  exact congrArg (phiTerm p) (if_neg ne)

theorem phiTermCountPresent (a : Nat) (l s : List Nat) (nd : s.Nodup) (h : a∈s) (ha : a∈l) : phiTermProduct s (a::l)=a*phiTermProduct s l := by
  induction nd with
  | nil => cases h
  | @cons p s all nd ih =>
    by_cases e : p=a
    · subst p
      have tail := phiTermCountAbsent a l s (fun hm=>all a hm rfl)
      change phiTerm a (if a=a then permCount a l+1 else permCount a l)*phiTermProduct s (a::l)=a*(phiTerm a (permCount a l)*phiTermProduct s l)
      rw [if_pos rfl,tail,phiTermSucc a _ (permCountPos ha)]
      exact mulAssoc _ _ _
    · have hs : a∈s := by
        cases h with
        | head => exact False.elim (e rfl)
        | tail _ hm => exact hm
      change phiTerm p (if p=a then permCount p l+1 else permCount p l)*phiTermProduct s (a::l)=a*(phiTerm p (permCount p l)*phiTermProduct s l)
      rw [if_neg e,ih hs]
      exact (mulAssoc _ _ _).symm.trans ((congrArg (·*phiTermProduct s l) (Nat.mul_comm _ _)).trans (mulAssoc _ _ _))

theorem phiFactorListValue (app : AppendLaw) (member : ProductMemberDvdLaw) (occurs : PrimeDivisorOccurrenceLaw)
    (total : PhiProductTotal) (old : PhiProductOld) (new : PhiProductNew) (one : PhiProductOne)
    (l : List Nat) (prime : ∀ p∈l,factorPrime p) : cleanPhiProd (prodNat l)=phiTermProduct l.dedup l := by
  induction l with
  | nil => exact one _ ((Peanlib.Compare.nTotientIff total 1 _).mpr rfl)
  | cons a l ih =>
    have hp := prime a (List.Mem.head _)
    have hprime : ∀ p∈l,factorPrime p := fun p h=>prime p (List.Mem.tail _ h)
    have ih' := ih hprime
    change cleanPhiProd (a*prodNat l)=phiTermProduct ((a::l).dedup) (a::l)
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]
      have hm : a∉l.dedup := fun ha=>h a ha rfl
      have hm' : a∉l := fun ha=>hm ((factorDedupMem a l).mpr ha)
      have no : ¬a∣prodNat l := fun hd=>hm' (primeProductOccurrenceValue app occurs l a hp hd hprime)
      have zero := permCountZero a l hm'
      change cleanPhiProd (a*prodNat l)=phiTerm a (if a=a then permCount a l+1 else permCount a l)*phiTermProduct l.dedup (a::l)
      rw [if_pos rfl,zero,phiTermCountAbsent a l _ hm]
      exact (phiProductNewValue total new a _ hp no).trans ((congrArg ((a-1)*·) ih').trans (congrArg (·*phiTermProduct l.dedup l) (Nat.one_mul (a-1))).symm)
    · rw [if_neg h]
      have hm : a∈l.dedup := by
        let : Decidable (a∈l.dedup) := factorsMemDec _ _
        apply Decidable.byContradiction
        intro no
        exact h (fun y hy e=>no (Eq.mpr (congrArg (fun t=>t∈l.dedup) e) hy))
      have hm' := (factorDedupMem a l).mp hm
      have hd := memberProductDvdValue app member l a hm'
      exact (phiProductOldValue total old a _ hp hd).trans ((congrArg (a*·) ih').trans (phiTermCountPresent a l _ (factorDedupNodup _) hm hm').symm)

theorem phiPrimeFactorProductValue (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (powerTotal : FactorPowerTotal) (unique : FactorJointUnique)
    (total : PhiProductTotal) (old : PhiProductOld) (new : PhiProductNew) (one : PhiProductOne)
    (n : Nat) (hn : n≠0) : cleanPhiProd n=prodNat ((cleanPrimeFactorsList n).dedup.map (fun p=>phiTerm p (Peanlib.FactorizationView.scalarFactor n p))) := by
  let l := cleanPrimeFactorsList n
  have eq : cleanPhiProd n=phiTermProduct l.dedup l := (congrArg cleanPhiProd (cleanFactorsProductValue app product n hn).symm).trans
    (phiFactorListValue app member occurs total old new one l (fun p hp=>factorPrimeAtMember base evenLaw advance terminal leastPrime hp))
  exact eq.trans (congrArg prodNat (factorMapNatCongr _ _ _ (fun p _=>congrArg (phiTerm p) (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs powerTotal unique n p))))

theorem phiProductMapMul (l : List Nat) (f g : Nat→Nat) : prodNat (l.map f)*prodNat (l.map g)=prodNat (l.map (fun p=>f p*g p)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (f a*prodNat (l.map f))*(g a*prodNat (l.map g))=(f a*g a)*prodNat (l.map (fun p=>f p*g p))
    exact (factorMulShuffle _ _ _ _).trans (congrArg ((f a*g a)*·) ih)

theorem phiTermTimesPrime (p e : Nat) (h : 0<e) : phiTerm p e*p=Nat.pow p e*(p-1) := by
  cases e with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ e =>
    change (Nat.pow p e*(p-1))*p=(Nat.pow p e*p)*(p-1)
    exact (mulAssoc _ _ _).trans ((congrArg (Nat.pow p e*·) (Nat.mul_comm _ _)).trans (mulAssoc _ _ _).symm)

theorem phiPrimeSetCrossValue (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (total : PhiProductTotal) (old : PhiProductOld) (new : PhiProductNew) (one : PhiProductOne) (zero : PhiProductZero)
    (n : Nat) : cleanPhiProd n*prodNat ((cleanPrimeFactorsList n).dedup.map id)=n*prodNat ((cleanPrimeFactorsList n).dedup.map (fun p=>p-1)) := by
  by_cases hn : n=0
  · subst n
    have z0 : cleanPhiProd 0=0 := zero _ ((Peanlib.Compare.nTotientIff total 0 _).mpr rfl)
    rw [z0,Nat.zero_mul,Nat.zero_mul]
  · let l := cleanPrimeFactorsList n
    have a : cleanPhiProd n=phiTermProduct l.dedup l := (congrArg cleanPhiProd (cleanFactorsProductValue app product n hn).symm).trans
      (phiFactorListValue app member occurs total old new one l (fun p hp=>factorPrimeAtMember base evenLaw advance terminal leastPrime hp))
    have b : n=countPowProduct l.dedup l := (cleanFactorsProductValue app product n hn).symm.trans (factorCountPowProduct l).symm
    exact (congrArg (·*prodNat (l.dedup.map id)) a).trans ((phiProductMapMul l.dedup (fun p=>phiTerm p (permCount p l)) id).trans
      ((congrArg prodNat (factorMapNatCongr _ _ _ (fun p hp=>phiTermTimesPrime p _ (permCountPos ((factorDedupMem p l).mp hp))))).trans
      ((phiProductMapMul l.dedup (fun p=>Nat.pow p (permCount p l)) (fun p=>p-1)).symm.trans (congrArg (·*prodNat (l.dedup.map (fun p=>p-1))) b.symm))))
theorem phiProdPositive (l : List Nat) (h : ∀ p∈l,0<p) : 0<prodNat l := by
  induction l with
  | nil => exact Nat.zero_lt_succ _
  | cons a l ih => exact Nat.mul_pos (h a (List.Mem.head _)) (ih (fun p hp=>h p (List.Mem.tail _ hp)))

theorem phiQuotWitness (n d q : Nat) (hd : 0<d) (e : n=d*q) : q=n/d := by
  apply (Peanlib.Compare.ndivIff n d q).mp
  intro rej
  apply rej
  · intro dz; exact False.elim (Nat.ne_of_gt hd dz)
  · intro h no
    apply no 0
    intro bad
    exact bad ((Peanlib.Compare.nltIff 0 d).mpr hd) ((Nat.add_zero _).trans e.symm)

theorem phiPrimeSetDivValue (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (total : PhiProductTotal) (old : PhiProductOld) (new : PhiProductNew) (one : PhiProductOne) (zero : PhiProductZero)
    (n : Nat) : cleanPhiProd n=(n/prodNat ((cleanPrimeFactorsList n).dedup.map id))*prodNat ((cleanPrimeFactorsList n).dedup.map (fun p=>p-1)) := by
  let l := (cleanPrimeFactorsList n).dedup
  let d := prodNat (l.map id)
  let r := prodNat (l.map (fun p=>p-1))
  have dp : 0<d := Eq.mpr (congrArg (Nat.lt 0) (factorProdMapId l)) (phiProdPositive l (fun p h=>Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower p (factorPrimeAtMember base evenLaw advance terminal leastPrime ((factorDedupMem p _).mp h)))))
  obtain ⟨q,e⟩ := primeSetProductDvdValue app product n
  have qv := phiQuotWitness n d q dp e
  have cross : cleanPhiProd n*d=n*r := phiPrimeSetCrossValue app product member base evenLaw advance terminal leastPrime occurs total old new one zero n
  have eq : d*cleanPhiProd n=d*(q*r) := (Nat.mul_comm _ _).trans (cross.trans ((congrArg (·*r) e).trans (mulAssoc _ _ _)))
  exact (cancel d _ _ ((nLtIff _ _).mpr dp) eq).trans (congrArg (·*r) qv)
end Peanlib.ScopeListSum
