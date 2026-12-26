import FiniteExact
import ZeroFactorExact
import Mathlib.Data.Nat.Factorization.LCM
namespace Peanlib.LCMProjection
open Peanlib.ScopeListSum Peanlib.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev sf := Peanlib.FactorizationView.scalarFactor
abbrev cleanFactorsLCM (a b:Nat) := (cleanPrimeFactorsList (Nat.lcm a b)).dedup
def leftWeight (a b p:Nat) := if sf b p≤sf a p then Nat.pow p (sf (Nat.lcm a b) p) else 1
def rightWeight (a b p:Nat) := if sf b p≤sf a p then 1 else Nat.pow p (sf (Nat.lcm a b) p)
def cleanLeft (a b:Nat) := prodNat ((cleanFactorsLCM a b).map (leftWeight a b))
def cleanRight (a b:Nat) := prodNat ((cleanFactorsLCM a b).map (rightWeight a b))
open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← instantiateMVars (← Elab.Term.elabType (← `(cleanPrimeFactorsList 0=[])))
  addDecl (.thmDecl {name:=`Peanlib.LCMProjection.zeroFactors,levelParams:=[],type:=t,value:=mkConst `ZeroFactor.ScopeListSum.digits_exact_zero})
  let env←getEnv
  for (a,b) in [(`Peanlib.LCMProjection.cleanLeft,`Nat.factorizationLCMLeft),(`Peanlib.LCMProjection.cleanRight,`Nat.factorizationLCMRight)] do
    let .ok true := Kernel.isDefEq env {} (mkConst a) (mkConst b) | throwError "native LCM scalar definition mismatch"

theorem quotientZero (d:Nat): 0/d=0 :=
  ((ndivIff 0 d 0).mp (fun reject=>reject (fun _=>rfl) (fun hp deny=>deny 0 (fun no=>no hp (Nat.mul_zero d))))).symm

theorem lcmZeroLeft (b:Nat): Nat.lcm 0 b=0 :=
  (congrArg (fun n=>n/(Nat.gcd 0 b)) (Nat.zero_mul b)).trans (quotientZero _)
theorem lcmZeroRight (a:Nat): Nat.lcm a 0=0 :=
  (congrArg (fun n=>n/(Nat.gcd a 0)) (Nat.mul_zero a)).trans (quotientZero _)

theorem factorizationLCMLeft_zero_left (b:Nat): cleanLeft 0 b=1 := by
  unfold cleanLeft cleanFactorsLCM
  rw [lcmZeroLeft, zeroFactors]
  rfl
theorem factorizationLCMLeft_zero_right (a:Nat): cleanLeft a 0=1 := by
  unfold cleanLeft cleanFactorsLCM
  rw [lcmZeroRight, zeroFactors]
  rfl
theorem factorizationLCRight_zero_left (b:Nat): cleanRight 0 b=1 := by
  unfold cleanRight cleanFactorsLCM
  rw [lcmZeroLeft, zeroFactors]
  rfl
theorem factorizationLCMRight_zero_right (a:Nat): cleanRight a 0=1 := by
  unfold cleanRight cleanFactorsLCM
  rw [lcmZeroRight, zeroFactors]
  rfl

theorem prodMapPositive (f:Nat→Nat) (l:List Nat) (h:∀ p∈l,0<f p) : 0<prodNat (l.map f) := by
  induction l with
  | nil=>exact Nat.succ_pos 0
  | cons p l ih=>exact Nat.mul_pos (h p (.head l)) (ih fun q hq=>h q (.tail p hq))
theorem leftWeightPositive (a b p:Nat) (h:factorPrime p):0<leftWeight a b p := by
  unfold leftWeight
  by_cases hle:sf b p≤sf a p
  · rw [if_pos hle]
    exact Nat.pow_pos (Nat.lt_trans (Nat.succ_pos 0) (factorPrimeLower p h))
  · rw [if_neg hle]
    exact Nat.succ_pos 0
theorem rightWeightPositive (a b p:Nat) (h:factorPrime p):0<rightWeight a b p := by
  unfold rightWeight
  by_cases hle:sf b p≤sf a p
  · rw [if_pos hle]
    exact Nat.succ_pos 0
  · rw [if_neg hle]
    exact Nat.pow_pos (Nat.lt_trans (Nat.succ_pos 0) (factorPrimeLower p h))

theorem factorizationLCMLeft_pos (a b:Nat):0<cleanLeft a b := by
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro product rest
  apply rest
  intro member rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro leastPrime rest
  apply rest
  intro occurs rest
  apply rest
  intro cancel rest
  apply rest
  intro total rest
  apply rest
  intro unique rest
  apply rest
  intro next sorted
  exact bad (prodMapPositive _ _ fun p hp=>leftWeightPositive a b p
    (factorPrimeAtMember base evenLaw advance terminal leastPrime ((factorDedupMem p _).mp hp)))

theorem factorizationLCMRight_pos (a b:Nat):0<cleanRight a b := by
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro product rest
  apply rest
  intro member rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro leastPrime rest
  apply rest
  intro occurs rest
  apply rest
  intro cancel rest
  apply rest
  intro total rest
  apply rest
  intro unique rest
  apply rest
  intro next sorted
  exact bad (prodMapPositive _ _ fun p hp=>rightWeightPositive a b p
    (factorPrimeAtMember base evenLaw advance terminal leastPrime ((factorDedupMem p _).mp hp)))

theorem splitPoint (a b p:Nat):leftWeight a b p*rightWeight a b p=Nat.pow p (sf (Nat.lcm a b) p) := by
  unfold leftWeight rightWeight
  by_cases h:sf b p≤sf a p
  · rw [if_pos h, if_pos h]
    exact Nat.mul_one _
  · rw [if_neg h,if_neg h]
    exact Nat.one_mul _

theorem reorderMul (a b c d:Nat):(a*b)*(c*d)=(a*c)*(b*d) := by
  calc
    _=a*(b*(c*d)):=Peanlib.Compare.mulAssoc _ _ _
    _=a*(c*(b*d)):=congrArg (a*·) ((Peanlib.Compare.mulAssoc b c d).symm.trans ((congrArg (·*d) (Nat.mul_comm b c)).trans (Peanlib.Compare.mulAssoc c b d)))
    _=(a*c)*(b*d):=(Peanlib.Compare.mulAssoc _ _ _).symm

theorem splitProd (a b:Nat) (l:List Nat):prodNat (l.map (leftWeight a b))*prodNat (l.map (rightWeight a b))=
    prodNat (l.map (fun p=>Nat.pow p (sf (Nat.lcm a b) p))) := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    change (leftWeight a b p*prodNat (l.map (leftWeight a b)))*(rightWeight a b p*prodNat (l.map (rightWeight a b)))=
      Nat.pow p (sf (Nat.lcm a b) p)*prodNat (l.map (fun p=>Nat.pow p (sf (Nat.lcm a b) p)))
    exact (reorderMul _ _ _ _).trans (congrArg₂ Nat.mul (splitPoint a b p) ih)

theorem lcmNonzero (a b:Nat) (ha:a≠0) (hb:b≠0): Nat.lcm a b≠0 := by
  intro e
  have ez:Nat.gcd a b*Nat.lcm a b=0:=(congrArg (Nat.gcd a b*·) e).trans (Nat.mul_zero _)
  exact Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)) ((lcmIdentity a b).symm.trans ez)

theorem factorizationLCMLeft_mul_factorizationLCMRight {a b:Nat} (ha:a≠0) (hb:b≠0): cleanLeft a b*cleanRight a b=Nat.lcm a b :=
  (splitProd a b (cleanFactorsLCM a b)).trans (digits_exact_finsupp (lcmNonzero a b ha hb))
end Peanlib.LCMProjection
#print axioms Peanlib.LCMProjection.factorizationLCMLeft_zero_left
#print axioms Peanlib.LCMProjection.factorizationLCMLeft_zero_right
#print axioms Peanlib.LCMProjection.factorizationLCRight_zero_left
#print axioms Peanlib.LCMProjection.factorizationLCMRight_zero_right
#print axioms Peanlib.LCMProjection.factorizationLCMLeft_pos
#print axioms Peanlib.LCMProjection.factorizationLCMRight_pos
#print axioms Peanlib.LCMProjection.factorizationLCMLeft_mul_factorizationLCMRight

#print axioms Peanlib.LCMProjection.splitProd
#print axioms Peanlib.LCMProjection.splitPoint
#print axioms Peanlib.LCMProjection.reorderMul
#print axioms Peanlib.LCMProjection.lcmNonzero
#print axioms Peanlib.Compare.lcmIdentity
#print axioms Nat.ne_of_gt
#print axioms Nat.pos_of_ne_zero
