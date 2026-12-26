import PrimorialView
import ValLcmView
import PowerView
namespace Peanlib.WeightedLcmView
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialView Peanlib.RoughCountView Peanlib.SmoothSubsetView Peanlib.LcmUptoView Peanlib.LcmProductValNative Peanlib.LcmPowerView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def weighted (w:Nat→Nat) (i:Nat) := prodNat ((pBelow (i+1)).map w)
theorem mapAppend (w:Nat→Nat) (l r:List Nat) : (l++r).map w=l.map w++r.map w := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (w a)) ih
theorem weightedTrue (w:Nat→Nat) (i:Nat) (h:factorPrime (i+1)) : weighted w (i+1)=weighted w i*w (i+1) := by
  unfold weighted pBelow
  rw [rangeAppend (i+1),filterAppend]
  have ht:pTest (i+1)=true := @decide_eq_true _ (Peanlib.FactorizationView.primeDecision (i+1)) h
  rw [List.filter_cons_of_pos ht,mapAppend,productAppend]
  exact congrArg (prodNat (((List.range (i+1)).filter pTest).map w)*·) (Nat.mul_one _)
theorem weightedFalse (w:Nat→Nat) (i:Nat) (h:¬factorPrime (i+1)) : weighted w (i+1)=weighted w i := by
  unfold weighted pBelow
  rw [rangeAppend (i+1),filterAppend]
  have ht:pTest (i+1)=false := @decide_eq_false _ (Peanlib.FactorizationView.primeDecision (i+1)) h
  rw [List.filter_cons_of_neg (fun e=>Bool.noConfusion (ht.symm.trans e))]
  exact congrArg (fun g=>prodNat (g.map w)) (cleanAppendNilNat _)
abbrev WStep (n i x y:Nat) := NPair (PrimePA (i+1)→NEx fun k=>NEx fun w=>NPair (nLog (i+1) n k) (NPair (PowPA (i+1) k w) (y=x*w))) ((PrimePA (i+1)→False)→y=x)
abbrev WSteps (n a b L:Nat) := ∀ i x y, NLt i L→Cell a b i x→Cell a b (i+1) y→WStep n i x y
theorem valueStep (app:AppendLaw) (n i:Nat) (w:Nat→Nat) (hw:∀ p:Nat,factorPrime p→w p=Nat.pow p (cleanLog p n)) : WStep n i (weighted w i) (weighted w (i+1)) := by
  intro deny; apply deny
  · intro hp
    have h:=primePAValue _ hp
    intro nk; apply nk (cleanLog (i+1) n); intro nw; apply nw (Nat.pow (i+1) (cleanLog (i+1) n))
    intro lg; apply lg (logWitness app (i+1) n)
    intro more; exact more (powerWitness app (i+1) (cleanLog (i+1) n)) ((weightedTrue w i h).trans (congrArg (weighted w i*·) (hw _ h)))
  · intro hp; exact weightedFalse w i (fun h=>hp (primePAFromValue _ h))
theorem stepValue (app:AppendLaw) (n:Nat) (w:Nat→Nat) (hw:∀ p:Nat,factorPrime p→w p=Nat.pow p (cleanLog p n)) {a b L:Nat} (tf:Table a b (L+1) (weighted w)) : WSteps n a b L := by
  intro i x y hi hx hy
  have h := (nLtIff _ _).mp hi
  rw [cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h))),cellUnique hy (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h)))]
  exact valueStep app n i w hw
end Peanlib.WeightedLcmView
#print axioms Peanlib.WeightedLcmView.stepValue
