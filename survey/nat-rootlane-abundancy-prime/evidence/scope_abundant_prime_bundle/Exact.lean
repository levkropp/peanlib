import Replay
import DivisorPowerView
namespace Peanlib.AbundancyPrimeExact
open Peanlib.ScopeListSum Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev cleanD (n : Nat) := properPlainSum n<n
abbrev cleanA (n : Nat) := n<properPlainSum n
abbrev GeoStep (a b c d n p:Nat) := ∀ i x y, NLt i n → Cell a b i x → Cell c d i y → NPair (Cell a b (i+1) (x+y)) (Cell c d (i+1) (y*p))
abbrev GeoBoundLaw := ∀ a b c d n p S V, NLt 1 p → Cell a b 0 0 → Cell c d 0 1 → Cell a b n S → Cell c d n V → GeoStep a b c d n p → NLt S V
def geo (p:Nat) : Nat→Nat
 | 0 => 0
 | k+1 => geo p k+Nat.pow p k
theorem geoBound (app:AppendLaw) (law:GeoBoundLaw) (p k:Nat) (hp:1<p) : geo p k<Nat.pow p k := by
  apply (nLtIff _ _).mp
  intro deny
  apply tableExists app (geo p) (k+1)
  intro a na
  apply na
  intro b sums
  apply tableExists app (Nat.pow p) (k+1)
  intro c nc
  apply nc
  intro d powers
  have step : GeoStep a b c d k p := by
    intro i x y hi hx hy
    have live := (nLtIff _ _).mp hi
    have H := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
    have F := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
    have ex := cellUnique hx (sums i H)
    have ey := cellUnique hy (powers i H)
    cases ex
    cases ey
    intro reject
    exact reject (sums (i+1) F) (powers (i+1) F)
  exact law a b c d k p (geo p k) (Nat.pow p k) ((nLtIff _ _).mpr hp) (firstCell sums) (firstCell powers) (lastCell sums) (lastCell powers) step deny
theorem rangeSnoc (k:Nat) : List.range (k+1)=List.range k++[k] :=
  (cleanRangeRange' (k+1)).trans ((divisorRangeSnoc 0 k).trans ((congrArg (fun t=>List.range' 0 k++[t]) (Nat.zero_add k)).trans (congrArg (·++[k]) (cleanRangeRange' k).symm)))
theorem mapAppend (f:Nat→Nat) (l r:List Nat) : (l++r).map f=l.map f++r.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (f a)) ih
theorem geoSum (p k:Nat) : sumNat ((List.range k).map (Nat.pow p))=geo p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rangeSnoc k,mapAppend,sigmaSumAppend,ih]
    change geo p k+(Nat.pow p k+0)=geo p k+Nat.pow p k
    rw [Nat.add_zero]
theorem properPowList (app : AppendLaw) (bounds : DivScalarBoundsLaw) (indexOrder : DivPairStrictLaw)
    (powerLaw : DivPrimePowLaw) (dvdLaw : DivPowerDvdLaw) (strictLaw : DivPowerStrictLaw)
    (p k : Nat) (hp:CleanNatPrime p) : properDivisorNatList (Nat.pow p k)=(List.range k).map (Nat.pow p) := by
  apply ascendingNatExt
  · exact divNatFilterPairwise _ _ (divisorRangeStrict indexOrder 1 (Nat.pow p k-1))
  · apply pairwiseMapValue (R:=fun a b : Nat=>a<b) (Nat.pow p)
    have h : (List.range k).Pairwise (·<·) := Eq.mpr (congrArg (List.Pairwise (·<·)) (cleanRangeRange' k)) (divisorRangeStrict indexOrder 0 k)
    exact pairwiseOnMembers h (fun a b _ _ h=>divisorPowerStrict app strictLaw p a b hp h)
  · intro d
    apply (properPrimePowMem app bounds powerLaw dvdLaw strictLaw p k d hp).trans
    constructor
    · intro ⟨j,hj,e⟩
      exact Eq.mpr (congrArg (fun t=>t∈(List.range k).map (Nat.pow p)) e) (sigmaMapMember (Nat.pow p) ((cleanRangeMem k j).mpr hj))
    · intro hm
      obtain ⟨j,hj,e⟩ := sigmaMapOrigin (Nat.pow p) (List.range k) hm
      exact ⟨j,(cleanRangeMem k j).mp hj,e⟩
theorem primeDefPow : ∀ {n m:Nat}, CleanNatPrime n → cleanD (Nat.pow n m) := by
  intro n m hp
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro previous geom
  apply previous
  intro app rest
  apply rest
  intro bounds rest
  apply rest
  intro active rest
  apply rest
  intro indexOrder rest
  apply rest
  intro powerLaw rest
  apply rest
  intro posLaw rest
  apply rest
  intro dvdLaw rest
  apply rest
  intro strictLaw rest
  apply rest
  intro mulLaw rest
  apply rest
  intro zeroLaw oneLaw
  have E := (sigmaMapIdSum (properDivisorNatList (Nat.pow n m))).trans ((congrArg sumNat (properPowList app bounds indexOrder powerLaw dvdLaw strictLaw n m hp)).trans (geoSum n m))
  have h := geoBound app geom n m ((Peanlib.MathlibView.primeIff n).mpr hp).1
  exact deny (Eq.mpr (congrArg (fun t=>t<Nat.pow n m) E) h)
theorem primeDef : ∀ {n:Nat}, CleanNatPrime n → cleanD n := by
  intro n h
  have D := primeDefPow (n:=n) (m:=1) h
  have E : Nat.pow n 1=n := Nat.one_mul n
  exact E ▸ D
theorem primeNotAb : ∀ {n:Nat}, CleanNatPrime n → ¬cleanA n := by
  intro n hp
  exact Nat.not_lt_of_ge (Nat.le_of_lt (primeDef hp))
theorem primeNotPerfect : ∀ {n:Nat}, CleanNatPrime n → ¬cleanPerfect n := by
  intro n hp h
  exact Nat.ne_of_lt (primeDef hp) h.1
abbrev genericUnit (n:Nat) := @IsUnit Nat Peanlib.MathlibView.natMonoid n
abbrev CleanGenericPrime (p:Nat) := p≠0 ∧ ¬ genericUnit p ∧ ∀ a b:Nat,p∣a*b→p∣a∨p∣b
abbrev CleanPrimePow (n:Nat) := ∃ p k:Nat,CleanGenericPrime p ∧ 0<k ∧ Nat.pow p k=n
theorem genericToCleanPrime (p : Nat) (h : CleanGenericPrime p) : CleanNatPrime p := by
  refine ⟨h.2.1,?_⟩
  intro a b e
  have hp : 0<p := Nat.zero_lt_of_ne_zero h.1
  have dvd : p∣a*b := ⟨1,e.symm.trans (Nat.mul_one p).symm⟩
  cases h.2.2 a b dvd with
  | inl da =>
    obtain ⟨q,ea⟩ := da
    have eq : p*(q*b)=p := (Peanlib.ScopeListSum.mulAssoc p q b).symm.trans ((congrArg (·*b) ea.symm).trans e.symm)
    have qb : q*b=1 := Nat.eq_of_mul_eq_mul_left hp (eq.trans (Nat.mul_one p).symm)
    exact Or.inr ⟨⟨b,q,(Nat.mul_comm b q).trans qb,qb⟩,rfl⟩
  | inr db =>
    obtain ⟨q,eb⟩ := db
    have eq : p*(q*a)=p := (Peanlib.ScopeListSum.mulAssoc p q a).symm.trans ((congrArg (·*a) eb.symm).trans ((Nat.mul_comm b a).trans e.symm))
    have qa : q*a=1 := Nat.eq_of_mul_eq_mul_left hp (eq.trans (Nat.mul_one p).symm)
    exact Or.inl ⟨⟨a,q,(Nat.mul_comm a q).trans qa,qa⟩,rfl⟩

theorem genericDefPow : ∀ {n:Nat}, CleanPrimePow n → cleanD n := by
  intro n ⟨p,k,hp,hk,e⟩
  exact e ▸ primeDefPow (n:=p) (m:=k) (genericToCleanPrime p hp)
end Peanlib.AbundancyPrimeExact
#print axioms Peanlib.AbundancyPrimeExact.geoBound
#print axioms Peanlib.AbundancyPrimeExact.geoSum
#print axioms Peanlib.AbundancyPrimeExact.properPowList
#print axioms Peanlib.AbundancyPrimeExact.primeDefPow
#print axioms Peanlib.AbundancyPrimeExact.primeDef
#print axioms Peanlib.AbundancyPrimeExact.primeNotAb
#print axioms Peanlib.AbundancyPrimeExact.primeNotPerfect
#print axioms Peanlib.AbundancyPrimeExact.genericDefPow
