import HyperTraceView
import PowerView
namespace Peanlib.HyperArithmeticView
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.HyperView Peanlib.HyperTraceView Peanlib.HyperPowerView
abbrev PowUnique := ∀ a n x y:Nat, PowPA a n x→PowPA a n y→x=y
abbrev HOne := ∀ m k z:Nat,H m 1 k z→z=m+k
abbrev HTwo := ∀ m k z:Nat,H m 2 k z→z=m*k
abbrev HThree := ∀ m k z:Nat,H m 3 k z→PowPA m k z
abbrev HSelf := ∀ m r z:Nat,H m (r+2) 1 z→z=m
abbrev HFour := ∀ r z:Nat,H 2 (r+1) 2 z→z=4
abbrev HOneHigher := ∀ r k z:Nat,H 1 (r+3) k z→z=1
abbrev NEven (n:Nat) := NEx fun k=>n=k+k
abbrev HZeroHigher := ∀ r k z:Nat,H 0 (r+4) k z→NPair (NEven k→z=1) ((NEven k→False)→z=0)
def cleanEvenDec (n:Nat) : Decidable (twiceNat n) := decidable_of_iff (n%2=0) ((evenDvd n).trans (dvdMod 2 n)).symm
def parityChoice (n:Nat) := @ite Nat (twiceNat n) (cleanEvenDec n) 1 0
theorem parityValue (k z:Nat) (h:NPair (NEven k→z=1) ((NEven k→False)→z=0)) : z=parityChoice k := by
  apply Stable.take; intro deny; apply h
  intro one zero
  letI : Decidable (twiceNat k) := cleanEvenDec k
  by_cases he:twiceNat k
  · apply deny
    unfold parityChoice
    rw [if_pos he]
    exact one ((nEvenIff k).mpr he)
  · apply deny
    unfold parityChoice
    rw [if_neg he]
    exact zero (fun h=>he ((nEvenIff k).mp h))
end Peanlib.HyperArithmeticView
#print axioms Peanlib.HyperArithmeticView.cleanEvenDec
#print axioms Peanlib.HyperArithmeticView.parityChoice
#print axioms Peanlib.HyperArithmeticView.parityValue
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Nat.instDecidablePredEven) (mkConst `Peanlib.HyperArithmeticView.cleanEvenDec) | throwError "actual pinned Even decision clean function not kernel-defeq"
  IO.println "actual whole Even decision function kernel-defeq"
