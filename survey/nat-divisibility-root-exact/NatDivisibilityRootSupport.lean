import NatRootProof
import ExactSquarefreeDecomp
import Mathlib.Data.Nat.Factorization.Root
namespace RootExtract.NatRoots
open RootExtract.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def floorRootCF (n a:Nat) : Nat := if n=0∨a=0 then 0 else prodNat ((cleanPrimeFactorsList a).dedup.map (fun p=>Nat.pow p (RootExtract.FactorizationView.scalarFactor a p/n)))
def ceilRootCF (n a:Nat) : Nat := if n=0∨a=0 then 0 else prodNat ((cleanPrimeFactorsList a).dedup.map (fun p=>Nat.pow p ((RootExtract.FactorizationView.scalarFactor a p+n-1)/n)))
def pCount (a p:Nat) := permCount p (cleanPrimeFactorsList a)
theorem certScalarCount (a p:Nat) : pCount a p = RootExtract.FactorizationView.scalarFactor a p := by
  apply Decidable.byContradiction
  intro bad
  apply RootFactorReplay.exportedNegative
  intro app rest;apply rest
  intro product rest;apply rest
  intro member rest;apply rest
  intro base rest;apply rest
  intro evenLaw rest;apply rest
  intro advance rest;apply rest
  intro terminal rest;apply rest
  intro leastPrime rest;apply rest
  intro occurs rest;apply rest
  intro cancel rest;apply rest
  intro total rest;apply rest
  intro unique rest;apply rest
  intro next sorted
  exact bad (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique a p)
theorem certPrimeMember (a p:Nat) (h:p∈cleanPrimeFactorsList a) : factorPrime p := by
  let : Decidable (factorPrime p) := RootExtract.FactorizationView.primeDecision p
  apply Decidable.byContradiction
  intro bad
  apply RootFactorReplay.exportedNegative
  intro app rest;apply rest
  intro product rest;apply rest
  intro member rest;apply rest
  intro base rest;apply rest
  intro evenLaw rest;apply rest
  intro advance rest;apply rest
  intro terminal rest;apply rest
  intro leastPrime rest;apply rest
  intro occurs rest;apply rest
  intro cancel rest;apply rest
  intro total rest;apply rest
  intro unique rest;apply rest
  intro next sorted
  exact bad (factorPrimeAtMember base evenLaw advance terminal leastPrime h)
theorem posPrime (p:Nat) (h:factorPrime p) : 0<p := Nat.lt_trans (Nat.succ_pos 0) (factorPrimeLower p h)
theorem nonzeroPrime (p:Nat) (h:factorPrime p) : p≠0 := RootExtract.SquareDecomp.nonzeroNat p (posPrime p h)
theorem nonzeroPow (p k:Nat) (h:p≠0) : Nat.pow p k≠0 := RootExtract.SquareDecomp.nonzeroNat _ (Nat.pow_pos (nPosNe p h))
theorem certPrimeCounts (p q:Nat) (h:factorPrime q) : pCount q p=if p=q then 1 else 0 := by
  apply Decidable.byContradiction
  intro bad
  apply RootFactorReplay.exportedNegative
  intro app rest;apply rest
  intro product rest;apply rest
  intro member rest;apply rest
  intro base rest;apply rest
  intro evenLaw rest;apply rest
  intro advance rest;apply rest
  intro terminal rest;apply rest
  intro leastPrime rest;apply rest
  intro occurs rest;apply rest
  intro cancel rest;apply rest
  intro total rest;apply rest
  intro unique rest;apply rest
  intro next sorted
  have e:=factorPowValue app product base evenLaw advance terminal leastPrime occurs cancel q h 1
  have ep : Nat.pow q 1=q := Nat.one_mul q
  rw [ep] at e
  exact bad (congrArg (permCount p) e)
theorem certPrimePowCounts (p q k:Nat) (h:factorPrime q) : pCount (Nat.pow q k) p=if p=q then k else 0 := by
  change permCount p (cleanPrimeFactorsList (Nat.pow q k))=_
  rw [certCountPow q p k (nonzeroPrime q h)]
  change k*pCount q p=_
  rw [certPrimeCounts p q h]
  by_cases e:p=q
  · rw [if_pos e,Nat.mul_one,if_pos e]
  · rw [if_neg e,Nat.mul_zero,if_neg e]
def powProduct (s:List Nat) (E:Nat→Nat) : Nat := prodNat (s.map (fun p=>Nat.pow p (E p)))
theorem powProductPos (s:List Nat) (E:Nat→Nat) (hp:∀ p∈s,factorPrime p) : 0<powProduct s E := by
  induction s with
  | nil=>exact Nat.succ_pos 0
  | cons p s ih=>
    change 0<Nat.pow p (E p)*powProduct s E
    exact Nat.mul_pos (Nat.pow_pos (posPrime p (hp p (List.Mem.head _)))) (ih (fun q h=>hp q (List.Mem.tail p h)))
theorem powProdCounts (s:List Nat) (E:Nat→Nat) (hp:∀ p∈s,factorPrime p) (nd:s.Nodup) (p:Nat) :
    (p∈s→pCount (powProduct s E) p=E p) ∧ (p∉s→pCount (powProduct s E) p=0) := by
  induction s with
  | nil=>
    refine ⟨(fun h=>by cases h),?_⟩
    intro h
    change permCount p (cleanPrimeFactorsList 1)=0
    rw [cleanFactorsOne];rfl
  | cons q s ih=>
    cases nd with
    | cons all tail =>
      have ps := hp q (List.Mem.head _)
      have hpt : ∀ x∈s,factorPrime x:=fun x hx=>hp x (List.Mem.tail q hx)
      have T := ih hpt tail
      have hc : pCount (powProduct (q::s) E) p = pCount (Nat.pow q (E q)) p + pCount (powProduct s E) p :=
        certCountMul (Nat.pow q (E q)) (powProduct s E) p (nonzeroPow q _ (nonzeroPrime q ps)) (RootExtract.SquareDecomp.nonzeroNat _ (powProductPos s E hpt))
      rw [certPrimePowCounts p q (E q) ps] at hc
      by_cases e:p=q
      · subst q
        have no:p∉s:=fun h=>all p h rfl
        rw [if_pos rfl] at hc
        have H := hc.trans (congrArg (E p+·) (T.2 no))
        rw [Nat.add_zero] at H
        exact ⟨fun _=>H,fun h=>False.elim (h (List.Mem.head _))⟩
      · rw [if_neg e,Nat.zero_add] at hc
        constructor
        · intro h
          have mem:p∈s:=by cases h with | head=>exact False.elim (e rfl) | tail _ h=>exact h
          exact hc.trans (T.1 mem)
        · intro h
          exact hc.trans (T.2 (fun hs=>h (List.Mem.tail q hs)))
theorem transformedRootCount (a:Nat) (f:Nat→Nat) (hzero:f 0=0) (p:Nat) :
    pCount (powProduct (cleanPrimeFactorsList a).dedup (fun u=>f (RootExtract.FactorizationView.scalarFactor a u))) p = f (pCount a p) := by
  let s:=(cleanPrimeFactorsList a).dedup
  let E:=fun u=>f (RootExtract.FactorizationView.scalarFactor a u)
  have hp : ∀ q∈s,factorPrime q := fun q h=>certPrimeMember a q ((factorDedupMem q _).mp h)
  have H := powProdCounts s E hp (factorDedupNodup _) p
  let : Decidable (p∈s):=factorsMemDec p s
  by_cases h:p∈s
  · exact (H.1 h).trans (congrArg f (certScalarCount a p).symm)
  · have z : pCount a p=0:=permCountZero p _ (fun hm=>h ((factorDedupMem p _).mpr hm))
    exact (H.2 h).trans (hzero.symm.trans (congrArg f z.symm))
theorem pCountDvdIff (a b:Nat) (ha:a≠0) (hb:b≠0) : a∣b ↔ ∀ p,pCount a p≤pCount b p := by
  constructor
  · rintro ⟨q,e⟩ p
    have hq:q≠0:=fun w=>hb (e.trans ((congrArg (a*·) w).trans (Nat.mul_zero a)))
    have H := certCountMul a q p ha hq
    have E : pCount b p = pCount a p+pCount q p := (congrArg (fun x=>pCount x p) e).trans H
    rw [E]; exact Nat.le_add_right _ _
  · intro h
    let : Decidable (a∣b) := RootExtract.SquareDecomp.dvdDecisionCF a b
    apply Decidable.byContradiction
    intro bad
    apply RootFactorReplay.exportedNegative
    intro app rest;apply rest
    intro product rest;apply rest
    intro member rest;apply rest
    intro base rest;apply rest
    intro evenLaw rest;apply rest
    intro advance rest;apply rest
    intro terminal rest;apply rest
    intro leastPrime rest;apply rest
    intro occurs rest;apply rest
    intro cancel rest;apply rest
    intro total rest;apply rest
    intro unique rest;apply rest
    intro next sorted
    have oa := factorOrdered app base evenLaw advance terminal next sorted a
    have ob := factorOrdered app base evenLaw advance terminal next sorted b
    have d := sublistProductDvd (orderedSublistOfCounts _ _ ob oa h)
    exact bad (Eq.mp (congrArg₂ (·∣·) (cleanFactorsProductValue app product a ha) (cleanFactorsProductValue app product b hb)) d)
theorem pCountEqual (a b:Nat) (ha:a≠0) (hb:b≠0) (h:∀p,pCount a p=pCount b p) : a=b := by
  have aD := (pCountDvdIff a b ha hb).mpr (fun p=>Nat.le_of_eq (h p))
  have bD := (pCountDvdIff b a hb ha).mpr (fun p=>Nat.le_of_eq (h p).symm)
  exact RootExtract.Compare.dvdEqual aD bD
end RootExtract.NatRoots
#print axioms RootExtract.NatRoots.floorRootCF
#print axioms RootExtract.NatRoots.ceilRootCF
#print axioms RootExtract.NatRoots.transformedRootCount
#print axioms RootExtract.NatRoots.pCountDvdIff
