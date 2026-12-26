import SignedRootProof
import CoprimeMulReplay
namespace RootExtract.NatExponent
open RootExtract.ScopeListSum RootExtract.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem coprimeCancel (m x n:Nat) (hg:Nat.gcd m n=1) (h:n∣m*x) : n∣x := by
  have cp : Nat.Coprime m n := hg
  have H := CoprimeMulReplay.exportedNegative m x n (fun d hn hm=>(nCoprimeIff m n).mpr cp d hm hn)
  exact ((nBiIff (nDvdIff n (m*x)) (nDvdIff n x)).mp H).mp h
theorem oneGcdZeroL (n:Nat) (h:Nat.gcd 0 n=1) : n=1 := by
  have hd := (gcdGreatest 0 n).2.2 n (dvdToZero n) (dvdSelf n)
  rw [h] at hd
  exact dvdEqual hd ⟨n,(Nat.one_mul _).symm⟩
theorem oneGcdZeroR (n:Nat) (h:Nat.gcd n 0=1) : n=1 := by
  have hd := (gcdGreatest n 0).2.2 n (dvdSelf n) (dvdToZero n)
  rw [h] at hd
  exact dvdEqual hd ⟨n,(Nat.one_mul _).symm⟩
theorem powOneCF (a:Nat) : Nat.pow a 1=a := Nat.one_mul a
theorem zeroPowCF (k:Nat) (hk:0<k) : Nat.pow 0 k=0 := Nat.zero_pow hk
theorem powPosNe (a k:Nat) (ha:a≠0) : Nat.pow a k≠0 := fun e=>Nat.not_lt_zero 0 (Eq.mp (congrArg (fun t:Nat=>0<t) e) (Nat.pow_pos (n:=k) (nPosNe a ha)))
theorem powInjectiveCF (x y k:Nat) (hk:0<k) (h:Nat.pow x k=Nat.pow y k) : x=y := by
  by_cases hx:x=0
  · by_cases hy:y=0
    · exact hx.trans hy.symm
    · rw [hx,zeroPowCF k hk] at h
      exact False.elim (powPosNe y k hy h.symm)
  by_cases hy:y=0
  · rw [hy,zeroPowCF k hk] at h
    exact False.elim (powPosNe x k hx h)
  have count (p:Nat) : permCount p (cleanPrimeFactorsList x)=permCount p (cleanPrimeFactorsList y) := by
    have H := (certCountPow x p k hx).symm.trans ((congrArg (fun n=>permCount p (cleanPrimeFactorsList n)) h).trans (certCountPow y p k hy))
    exact RootExtract.Compare.mulCancel hk H
  have xe : x=prodNat (cleanPrimeFactorsList x) := (certProductCount x hx).trans (factorCountPowProduct _)
  have ye : y=prodNat (cleanPrimeFactorsList y) := (certProductCount y hy).trans (factorCountPowProduct _)
  exact xe.trans ((prodPermValue (permCountComplete _ _ count)).trans ye.symm)
theorem powRootCoprime (a b m n:Nat) (hg:Nat.gcd m n=1) (h:Nat.pow a m=Nat.pow b n) : ∃ r, a=Nat.pow r n ∧ b=Nat.pow r m := by
  by_cases hm:m=0
  · have hn := oneGcdZeroL n (hm ▸ hg)
    subst m; subst n; rw [powOneCF] at h
    exact ⟨a,(powOneCF a).symm, h.symm⟩
  by_cases hn:n=0
  · have hm' := oneGcdZeroR m (hn ▸ hg)
    subst m; subst n; rw [powOneCF] at h
    exact ⟨b,h,(powOneCF b).symm⟩
  have hmpos := nPosNe m hm
  have hnpos := nPosNe n hn
  by_cases ha:a=0
  · have hb : b=0 := Decidable.byContradiction (fun hb=>powPosNe b n hb (h.symm.trans (ha ▸ zeroPowCF m hmpos)))
    exact ⟨0,ha.trans (zeroPowCF n hnpos).symm,hb.trans (zeroPowCF m hmpos).symm⟩
  have hb : b≠0 := fun e=>powPosNe a m ha (h.trans (e ▸ zeroPowCF n hnpos))
  have each (p:Nat) : n∣permCount p (cleanPrimeFactorsList a) := by
    have e := (certCountPow a p m ha).symm.trans ((congrArg (fun u=>permCount p (cleanPrimeFactorsList u)) h).trans (certCountPow b p n hb))
    exact coprimeCancel m _ n hg ⟨_,e⟩
  obtain ⟨r,hr⟩ := rootOfPowerList n (cleanPrimeFactorsList a).dedup (fun p=>permCount p (cleanPrimeFactorsList a)) (fun p _=>each p)
  have ar : a=Nat.pow r n := (certProductCount a ha).trans hr.symm
  have e : Nat.pow b n = Nat.pow (Nat.pow r m) n := by
    calc
      _ = Nat.pow a m := h.symm
      _ = Nat.pow (Nat.pow r n) m := congrArg (fun t=>Nat.pow t m) ar
      _ = Nat.pow r (n*m) := nPowMulExp _ _ _
      _ = Nat.pow r (m*n) := congrArg (Nat.pow r) (Nat.mul_comm _ _)
      _ = Nat.pow (Nat.pow r m) n := (nPowMulExp _ _ _).symm
  exact ⟨r,ar,powInjectiveCF b (Nat.pow r m) n hnpos e⟩
end RootExtract.NatExponent
#print axioms RootExtract.NatExponent.coprimeCancel
#print axioms RootExtract.NatExponent.powRootCoprime
