import RoughView
import Mathlib.NumberTheory.Primorial
namespace Peanlib.PrimorialView
open Peanlib.ScopeListSum Peanlib.SmoothSubsetView Peanlib.RoughCountView Peanlib.Compare
def cleanPrimorial (n:Nat) := prodNat ((pBelow (n+1)).map id)
theorem mapIdClean (l:List Nat) : l.map id=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih
theorem filterAppend (f:Nat→Bool) (l r:List Nat) : (l++r).filter f=l.filter f++r.filter f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a::(l++r)).filter f=(a::l).filter f++r.filter f
    by_cases h:f a=true
    · rw [List.filter_cons_of_pos h,List.filter_cons_of_pos h]; exact congrArg (List.cons a) ih
    · rw [List.filter_cons_of_neg h,List.filter_cons_of_neg h]; exact ih
theorem productAppend (l r:List Nat) : prodNat (l++r)=prodNat l*prodNat r := by
  induction l with
  | nil => exact (Nat.one_mul _).symm
  | cons a l ih =>
    change a*prodNat (l++r)=a*prodNat l*prodNat r
    exact (congrArg (a*·) ih).trans (Peanlib.Compare.mulAssoc _ _ _).symm
theorem rangeAppend (n:Nat) : List.range (n+1)=List.range n++[n] := (cleanRangeRange' _).trans ((divisorRangeSnoc 0 n).trans (congrArg₂ List.append (cleanRangeRange' n).symm (congrArg (fun v=>[v]) (Nat.zero_add _))))
theorem primorialTrue (n:Nat) (h:factorPrime (n+1)) : cleanPrimorial (n+1)=cleanPrimorial n*(n+1) := by
  unfold cleanPrimorial; rw [mapIdClean,mapIdClean]; unfold pBelow
  rw [rangeAppend (n+1),filterAppend]
  have ht:pTest (n+1)=true := @decide_eq_true _ (Peanlib.FactorizationView.primeDecision (n+1)) h
  rw [List.filter_cons_of_pos ht,productAppend]
  exact congrArg (prodNat ((List.range (n+1)).filter pTest)*·) (Nat.mul_one _)
theorem primorialFalse (n:Nat) (h:¬factorPrime (n+1)) : cleanPrimorial (n+1)=cleanPrimorial n := by
  unfold cleanPrimorial; rw [mapIdClean,mapIdClean]; unfold pBelow
  rw [rangeAppend (n+1),filterAppend]
  have ht:pTest (n+1)=false := @decide_eq_false _ (Peanlib.FactorizationView.primeDecision (n+1)) h
  rw [List.filter_cons_of_neg (fun e=>Bool.noConfusion (ht.symm.trans e))]
  exact congrArg prodNat (cleanAppendNilNat _)
abbrev StepLaw (a b L:Nat) := ∀ j x y, NLt j L → Cell a b j x → Cell a b (j+1) y → NPair (PrimePA (j+1)→y=x*(j+1)) ((PrimePA (j+1)→False)→y=x)
theorem valueStep (j:Nat) : NPair (PrimePA (j+1)→cleanPrimorial (j+1)=cleanPrimorial j*(j+1)) ((PrimePA (j+1)→False)→cleanPrimorial (j+1)=cleanPrimorial j) := by
  intro d; apply d
  · intro pp; exact primorialTrue j (primePAValue _ pp)
  · intro pp; exact primorialFalse j (fun h=>pp (primePAFromValue _ h))
theorem stepLaw {a b L:Nat} (tf:Table a b (L+1) cleanPrimorial) : StepLaw a b L := by
  intro j x y hj cx cy
  have h := (nLtIff _ _).mp hj
  rw [cellUnique cx (tf j ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h))),cellUnique cy (tf (j+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h)))]
  exact valueStep j
end Peanlib.PrimorialView
#print axioms Peanlib.PrimorialView.cleanPrimorial
#print axioms Peanlib.PrimorialView.stepLaw
