namespace Peanlib.ScopeListSum

theorem factorDedupReplicate (p k : Nat) (hk : k≠0) : (List.replicate k p).dedup=[p] := by
  induction k with
  | zero => exact False.elim (hk rfl)
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (p::List.replicate (k+1) p).dedup=[p]
      rw [factorDedupStep,ih (fun e=>Nat.noConfusion e)]
      exact if_neg (fun h=>h p (List.Mem.head []) rfl)

theorem phiPowAddClean (p a b : Nat) : Nat.pow p (a+b)=Nat.pow p a*Nat.pow p b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih =>
    change Nat.pow p (a+b)*p=Nat.pow p a*(Nat.pow p b*p)
    exact (congrArg (·*p) ih).trans (mulAssoc _ _ _)

theorem phiPowExponentProduct (p a b : Nat) : Nat.pow (Nat.pow p a) b=Nat.pow p (a*b) := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ih =>
    change Nat.pow (Nat.pow p a) b*Nat.pow p a=Nat.pow p (a*(b+1))
    exact (congrArg (·*Nat.pow p a) ih).trans ((phiPowAddClean _ _ _).symm.trans (congrArg (Nat.pow p) (Nat.mul_succ a b).symm))

theorem phiSubPositive (p : Nat) (hp : 2≤p) : 0<p-1 := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hp)
  | succ p =>
    cases p with
    | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hp))
    | succ p => exact Nat.zero_lt_succ _

theorem phiPowQuot (p a b : Nat) (hp : 0<p) (h : b≤a) : Nat.pow p a/Nat.pow p b=Nat.pow p (a-b) :=
  (phiQuotWitness (Nat.pow p a) (Nat.pow p b) (Nat.pow p (a-b)) (Nat.pow_pos hp)
    ((congrArg (Nat.pow p) (addSub h).symm).trans (phiPowAddClean _ _ _))).symm

theorem phiMulDiff (u v : Nat) (h : 0<v) : u*v-u=u*(v-1) := by
  have e : u+u*(v-1)=u*v := ((congrArg (·+u*(v-1)) (Nat.mul_one u).symm).trans (Nat.mul_add u 1 (v-1)).symm).trans (congrArg (u*·) (addSub h))
  exact (readSub e).symm

theorem phiPrimePowDivProductValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (total : PhiProductTotal) (old : PhiProductOld) (new : PhiProductNew) (one : PhiProductOne)
    (p k : Nat) (hp : factorPrime p) (hk : 0<k) :
    Nat.pow (Nat.pow p k) (cleanPhiProd (Nat.pow p k))/prodNat ((cleanPrimeFactorsList (Nat.pow p k)).dedup.map (fun q=>Nat.pow q (cleanPhiProd (Nat.pow p k)/(q-1)))) =
      Nat.pow p (Nat.pow p (k-1)*((p-1)*k-1)) := by
  let u := Nat.pow p (k-1)
  let v := (p-1)*k
  have pe : cleanPhiProd (Nat.pow p k)=u*(p-1) := by
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hk)
    | succ k => exact phiPrimePowSuccValue app product base evenLaw advance terminal leastPrime occurs total old new one p k hp
  have pp : 0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower p hp)
  have pred : 0<p-1 := phiSubPositive p (factorPrimeLower p hp)
  have vpos : 0<v := Nat.mul_pos pred hk
  have dedup : (cleanPrimeFactorsList (Nat.pow p k)).dedup=[p] :=
    (congrArg List.dedup (factorPowValue app product base evenLaw advance terminal leastPrime occurs cancel p hp k)).trans (factorDedupReplicate p k (Nat.ne_of_gt hk))
  have qe : cleanPhiProd (Nat.pow p k)/(p-1)=u := (phiQuotWitness _ _ _ pred (pe.trans (Nat.mul_comm _ _))).symm
  have den : prodNat ((cleanPrimeFactorsList (Nat.pow p k)).dedup.map (fun q=>Nat.pow q (cleanPhiProd (Nat.pow p k)/(q-1))))=Nat.pow p u := by
    rw [dedup]
    change Nat.pow p (cleanPhiProd (Nat.pow p k)/(p-1))*1=Nat.pow p u
    rw [qe,Nat.mul_one]
  have num : Nat.pow (Nat.pow p k) (cleanPhiProd (Nat.pow p k))=Nat.pow p (u*v) := by
    rw [pe,phiPowExponentProduct]
    apply congrArg (Nat.pow p)
    exact (Nat.mul_comm k (u*(p-1))).trans (mulAssoc _ _ _)
  rw [num,den]
  have bnd : u≤u*v := Eq.mp (congrArg (·≤u*v) (Nat.mul_one u)) (Nat.mul_le_mul_left u vpos)
  exact (phiPowQuot p (u*v) u pp bnd).trans (congrArg (Nat.pow p) (phiMulDiff u v vpos))
end Peanlib.ScopeListSum
