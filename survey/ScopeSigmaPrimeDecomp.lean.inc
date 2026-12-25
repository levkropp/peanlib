namespace Peanlib.ScopeListSum
abbrev SigmaPrimeNoMul := ∀ p a b : Nat,PrimePA p→(DvdGraphPA p a→False)→(DvdGraphPA p b→False)→DvdGraphPA p (a*b)→False

theorem sigmaPrimeNoOne (bounds : DivScalarBoundsLaw) (p : Nat) (hp : factorPrime p) : ¬p∣1 := by
  intro h
  have b := divScalarBoundsValue bounds 1 p (fun h=>Nat.noConfusion h) h
  exact Nat.not_lt_of_ge b.2 (factorPrimeLower _ hp)

theorem sigmaPrimeNoDistinct (p q : Nat) (hp : factorPrime p) (hq:factorPrime q) (ne:p≠q) : ¬p∣q := by
  intro h
  apply primePAFromValue q hq
  intro _ rule
  exact ne (rule p (divisorDvdGraph h) (Nat.ne_of_gt (factorPrimeLower p hp)))

theorem sigmaPrimeNoProduct (law : SigmaPrimeNoMul) (p a b : Nat) (hp:factorPrime p) (ha:¬p∣a) (hb:¬p∣b) : ¬p∣a*b :=
  fun h=>law p a b (primePAFromValue p hp) (fun h=>ha (divisorDvdValue h)) (fun h=>hb (divisorDvdValue h)) (divisorDvdGraph h)

theorem sigmaPrimeNoPower (bounds : DivScalarBoundsLaw) (law:SigmaPrimeNoMul) (p q e : Nat) (hp:factorPrime p) (hq:factorPrime q) (ne:p≠q) : ¬p∣Nat.pow q e := by
  induction e with
  | zero => exact sigmaPrimeNoOne bounds p hp
  | succ e ih => exact sigmaPrimeNoProduct law p (Nat.pow q e) q hp ih (sigmaPrimeNoDistinct p q hp hq ne)

theorem sigmaPrimeNoList (bounds : DivScalarBoundsLaw) (law:SigmaPrimeNoMul) (p : Nat) (f : Nat→Nat) (s : List Nat)
    (hp:factorPrime p) (hs:∀ q∈s,factorPrime q) (hn:p∉s) : ¬p∣prodNat (s.map (fun q=>Nat.pow q (f q))) := by
  induction s with
  | nil => exact sigmaPrimeNoOne bounds p hp
  | cons q s ih =>
    exact sigmaPrimeNoProduct law p (Nat.pow q (f q)) _ hp
      (sigmaPrimeNoPower bounds law p q (f q) hp (hs q (List.Mem.head _)) (fun e=>hn (Eq.mpr (congrArg (fun t=>t∈q::s) e) (List.Mem.head _))))
      (ih (fun q hq=>hs q (List.Mem.tail _ hq)) (fun hm=>hn (List.Mem.tail _ hm)))

theorem sigmaPowCoprime (app:AppendLaw) (powerLaw : DivPrimePowLaw) (trans : DivTransLaw) (p e x : Nat) (hp:factorPrime p) (h:¬p∣x) : Nat.Coprime (Nat.pow p e) x := by
  apply (Peanlib.Compare.nCoprimeIff _ _).mp
  intro d hd hx
  obtain ⟨j,hj,e⟩ := divisorPrimePowExponent app powerLaw p e d hp (divisorDvdValue hd)
  cases j with
  | zero => exact e
  | succ j =>
    have pd : p∣d := ⟨Nat.pow p j,e.trans (Nat.mul_comm _ _)⟩
    exact False.elim (h (divisorDvdValue (trans p d x (divisorDvdGraph pd) hx)))

theorem sigmaProductOfPowers
    (app : AppendLaw) (bounds : DivScalarBoundsLaw) (active : DivScalarActiveLaw) (prod : DivGcdProductLaw)
    (recover : DivGcdRecoverLaw) (left : DivCoprimeLeftLaw) (symm : DivCoprimeSymmLaw) (gcdDvd : DivGcdDvdRight)
    (power : DivPowerMulBase) (one : OneDvdLaw) (onePow : SigmaPowerOneLaw) (trans:DivTransLaw) (noMul:SigmaPrimeNoMul)
    (powLaw:DivPrimePowLaw) (posLaw:SigmaPowerPosLaw) (dvdLaw:DivPowerDvdLaw) (strictLaw:DivPowerStrictLaw) (mulLaw:DivPowerMulLaw)
    (k : Nat) (f : Nat→Nat) (s : List Nat) (nd:s.Nodup) (pr:∀ p∈s,factorPrime p) :
    divisorSigma k (prodNat (s.map (fun p=>Nat.pow p (f p))))=prodNat (s.map (fun p=>sumNat ((List.range (f p+1)).map (fun j=>Nat.pow p (j*k))))) := by
  induction nd with
  | nil => exact divisorSigmaOne one onePow k
  | @cons p s ne nd ih =>
    have hp:=pr p (List.Mem.head _)
    have restPr : ∀ q∈s,factorPrime q := fun q hq=>pr q (List.Mem.tail _ hq)
    have cp := sigmaPowCoprime app powLaw trans p (f p) _ hp (sigmaPrimeNoList bounds noMul p f s hp restPr (fun h=>ne p h rfl))
    change divisorSigma k (Nat.pow p (f p)*prodNat (s.map (fun q=>Nat.pow q (f q))))=sumNat ((List.range (f p+1)).map (fun j=>Nat.pow p (j*k)))*prodNat (s.map (fun p=>sumNat ((List.range (f p+1)).map (fun j=>Nat.pow p (j*k)))))
    rw [divisorSigmaMulValue app bounds active prod recover left symm gcdDvd power k _ _ cp,
      divisorSigmaPrimePow app bounds (fun _ _ h=>h) powLaw posLaw dvdLaw strictLaw mulLaw k p (f p) hp,ih restPr]

def sigmaFactorProduct (k n : Nat) := prodNat ((cleanPrimeFactorsList n).dedup.map (fun p=>sumNat ((List.range (Peanlib.FactorizationView.scalarFactor n p+1)).map (fun j=>Nat.pow p (j*k)))))

theorem sigmaFactorProductValue (app : AppendLaw) (fprod : FactorProductLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw)
    (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw) (occurs : PrimeDivisorOccurrenceLaw) (total : FactorPowerTotal) (unique : FactorJointUnique)
    (bounds : DivScalarBoundsLaw) (active : DivScalarActiveLaw) (prod : DivGcdProductLaw)
    (recover : DivGcdRecoverLaw) (left : DivCoprimeLeftLaw) (symm : DivCoprimeSymmLaw) (gcdDvd : DivGcdDvdRight)
    (power : DivPowerMulBase) (one : OneDvdLaw) (onePow : SigmaPowerOneLaw) (trans:DivTransLaw) (noMul:SigmaPrimeNoMul)
    (powLaw:DivPrimePowLaw) (posLaw:SigmaPowerPosLaw) (dvdLaw:DivPowerDvdLaw) (strictLaw:DivPowerStrictLaw) (mulLaw:DivPowerMulLaw)
    (k n : Nat) (hn:n≠0) : divisorSigma k n=sigmaFactorProduct k n := by
  have e:=factorPrimeSetPowerProduct app fprod base evenLaw advance terminal leastPrime occurs total unique n hn
  exact (congrArg (divisorSigma k) e).trans (sigmaProductOfPowers app bounds active prod recover left symm gcdDvd power one onePow trans noMul powLaw posLaw dvdLaw strictLaw mulLaw k _ _ (factorDedupNodup _) (fun p hp=>factorPrimeAtMember base evenLaw advance terminal leastPrime ((factorDedupMem p _).mp hp)))

theorem sigmaZeroRangeValue (app:AppendLaw) (zeroPow:SigmaPowerZeroLaw) (p : Nat) (l : List Nat) : sumNat (l.map (fun j=>Nat.pow p (j*0)))=l.length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change Nat.pow p (j*0)+sumNat (l.map (fun j=>Nat.pow p (j*0)))=l.length+1
    rw [Nat.mul_zero,sigmaPowerZeroValue app zeroPow,ih,Nat.add_comm 1]

theorem sigmaRangeActualLength (n : Nat) : (List.range n).length=n := by
  -- use the axiom-free range-loop comparison from the prime-power module
  exact (congrArg List.length (cleanRangeRange' n)).trans (sigmaRangeLength 0 n)

theorem sigmaFactorProductZero (app:AppendLaw) (zeroPow:SigmaPowerZeroLaw) (n : Nat) : sigmaFactorProduct 0 n=prodNat ((cleanPrimeFactorsList n).dedup.map (fun p=>Peanlib.FactorizationView.scalarFactor n p+1)) := by
  apply congrArg prodNat
  exact factorMapNatCongr _ _ _ (fun p hp=>(sigmaZeroRangeValue app zeroPow p _).trans (sigmaRangeActualLength _))

theorem sigmaFactorProductOne (n : Nat) : sigmaFactorProduct 1 n=prodNat ((cleanPrimeFactorsList n).dedup.map (fun p=>sumNat ((List.range (Peanlib.FactorizationView.scalarFactor n p+1)).map (Nat.pow p)))) := by
  apply congrArg prodNat
  apply factorMapNatCongr
  intro p hp
  apply congrArg sumNat
  exact factorMapNatCongr _ _ _ (fun j hj=>congrArg (Nat.pow p) (Nat.mul_one j))
end Peanlib.ScopeListSum
