import PrimorialView
namespace Peanlib.PrimorialSplitView
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.SmoothSubsetView Peanlib.RoughCountView Peanlib.PrimorialView
def cleanSuffix (m n:Nat) := prodNat (((List.range' (m+1) ((m+n+1)-(m+1))).filter pTest).map id)
def cleanPrimeProd (n:Nat) := prodNat ((pBelow n.succ).map id)
theorem suffixLength (m n:Nat) : (m+n+1)-(m+1)=n := (Peanlib.Compare.readSub (Nat.add_right_comm m 1 n)).symm
theorem suffixZero (m:Nat) : cleanSuffix m 0=1 := by
  unfold cleanSuffix; rw [suffixLength m 0]; rfl
theorem suffixTrue (m n:Nat) (h:factorPrime (m+n+1)) : cleanSuffix m (n+1)=cleanSuffix m n*(m+n+1) := by
  unfold cleanSuffix; rw [suffixLength,suffixLength,mapIdClean,mapIdClean,divisorRangeSnoc,filterAppend]
  rw [Nat.add_right_comm m 1 n]
  have ht:pTest (m+n+1)=true := @decide_eq_true _ (Peanlib.FactorizationView.primeDecision (m+n+1)) h
  rw [List.filter_cons_of_pos ht,productAppend]
  exact congrArg (prodNat ((List.range' (m+1) n).filter pTest)*·) (Nat.mul_one _)
theorem suffixFalse (m n:Nat) (h:¬factorPrime (m+n+1)) : cleanSuffix m (n+1)=cleanSuffix m n := by
  unfold cleanSuffix; rw [suffixLength,suffixLength,mapIdClean,mapIdClean,divisorRangeSnoc,filterAppend]
  rw [Nat.add_right_comm m 1 n]
  have ht:pTest (m+n+1)=false := @decide_eq_false _ (Peanlib.FactorizationView.primeDecision (m+n+1)) h
  rw [List.filter_cons_of_neg (fun e=>Bool.noConfusion (ht.symm.trans e))]
  exact congrArg prodNat (cleanAppendNilNat _)
abbrev OffsetStep (a b L m:Nat) := ∀ j x y, NLt j L→Cell a b j x→Cell a b (j+1) y→NPair (PrimePA (m+j+1)→y=x*(m+j+1)) ((PrimePA (m+j+1)→False)→y=x)
theorem offsetValue (m j:Nat) : NPair (PrimePA (m+j+1)→cleanSuffix m (j+1)=cleanSuffix m j*(m+j+1)) ((PrimePA (m+j+1)→False)→cleanSuffix m (j+1)=cleanSuffix m j) := by
  intro deny; apply deny
  · intro h; exact suffixTrue m j (primePAValue _ h)
  · intro h; exact suffixFalse m j (fun hp=>h (primePAFromValue _ hp))
theorem suffixStep {a b L m:Nat} (tf:Table a b (L+1) (cleanSuffix m)) : OffsetStep a b L m := by
  intro j x y hj cx cy
  have h := (nLtIff _ _).mp hj
  rw [cellUnique cx (tf j ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h))),cellUnique cy (tf (j+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h)))]
  exact offsetValue m j
theorem primStepOffset {a b L m:Nat} (tf:Table a b (L+1) (fun j=>cleanPrimorial (m+j))) : OffsetStep a b L m := by
  intro j x y hj cx cy
  have h := (nLtIff _ _).mp hj
  rw [cellUnique cx (tf j ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h))),cellUnique cy (tf (j+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h)))]
  exact valueStep (m+j)
end Peanlib.PrimorialSplitView
#print axioms Peanlib.PrimorialSplitView.cleanSuffix
#print axioms Peanlib.PrimorialSplitView.suffixStep
