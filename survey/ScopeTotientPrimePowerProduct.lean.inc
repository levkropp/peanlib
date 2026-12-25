namespace Peanlib.ScopeListSum

theorem phiPrimePowSuccValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (total : PhiProductTotal) (old : PhiProductOld) (new : PhiProductNew) (one : PhiProductOne)
    (p k : Nat) (hp : factorPrime p) : cleanPhiProd (Nat.pow p (k+1))=Nat.pow p k*(p-1) := by
  induction k with
  | zero =>
    have no : ¬p∣1 := by
      intro hd
      have hm := factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs (fun h=>Nat.noConfusion h : (1:Nat)≠0) hp hd
      rw [cleanFactorsOne] at hm
      cases hm
    change cleanPhiProd (1*p)=1*(p-1)
    have h : cleanPhiProd 1=1 := one _ ((Peanlib.Compare.nTotientIff total 1 _).mpr rfl)
    exact (congrArg cleanPhiProd (Nat.mul_comm 1 p)).trans ((phiProductNewValue total new p 1 hp no).trans ((congrArg ((p-1)*·) h).trans ((Nat.mul_one _).trans (Nat.one_mul _).symm)))
  | succ k ih =>
    have pd : p∣Nat.pow p (k+1) := ⟨Nat.pow p k,Nat.mul_comm _ _⟩
    change cleanPhiProd (Nat.pow p (k+1)*p)=(Nat.pow p k*p)*(p-1)
    exact (congrArg cleanPhiProd (Nat.mul_comm _ _)).trans ((phiProductOldValue total old p _ hp pd).trans
      ((congrArg (p*·) ih).trans ((mulAssoc _ _ _).symm.trans (congrArg (·*(p-1)) (Nat.mul_comm _ _)))))

theorem phiCleanDivLe (n k : Nat) : n/k≤n := by
  cases k with
  | zero => exact Eq.mpr (congrArg (·≤n) (Peanlib.Compare.byZero n)) (Nat.zero_le _)
  | succ k =>
    let q := n/(k+1)
    have h : q≤(k+1)*q := Eq.mp (congrArg (·≤(k+1)*q) (Nat.one_mul q)) (Nat.mul_le_mul_right q (Nat.succ_le_succ (Nat.zero_le _)))
    exact Nat.le_trans h (Eq.mp (congrArg ((k+1)*q≤·) (Peanlib.Compare.splitNat (Nat.succ_pos k) n)) (Nat.le_add_right ((k+1)*q) (n%(k+1))))

theorem phiPrimePowProductDvd (app : AppendLaw) (product : FactorProductLaw) (n : Nat) :
    prodNat ((cleanPrimeFactorsList n).dedup.map (fun p=>Nat.pow p (cleanPhiProd n/(p-1))))∣Nat.pow n (cleanPhiProd n) := by
  let l := (cleanPrimeFactorsList n).dedup
  let k := cleanPhiProd n
  have d := factorProductPointDvd l (fun p=>Nat.pow p (k/(p-1))) (fun p=>Nat.pow p k) (fun p _=>factorPowDvdLe p (phiCleanDivLe k (p-1)))
  have d' := Eq.mpr (congrArg (fun x=>prodNat (l.map (fun p=>Nat.pow p (k/(p-1))))∣x) (factorPowListProduct l k)) d
  exact primeSetDvdTrans d' (factorPowDvdBase (primeSetProductDvdValue app product n) k)
end Peanlib.ScopeListSum
