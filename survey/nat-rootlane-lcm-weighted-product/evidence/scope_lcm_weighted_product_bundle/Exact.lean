import Replay
import WeightedView
namespace Peanlib.LcmWeightedExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.LcmUptoView Peanlib.LcmProductValNative Peanlib.WeightedLcmView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem factorLog (n:Nat) {p:Nat} (hp:factorPrime p) : cleanFactor (cleanLcmUpto n) p=cleanLog p n := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro law other
  apply tableExists app cleanLcmUpto (n+1)
  intro a ax; apply ax; intro b tf
  exact deny (law p a b n (cleanLcmUpto n) (cleanLog p n) (cleanFactor (cleanLcmUpto n) p) (primePAFromValue _ hp) (firstCell tf) (lastCell tf) (stepsValue tf) (logWitness app p n) (valWitness app p (cleanLcmUpto n) hp))
theorem weightedEq (n:Nat) (w:Nat→Nat) (hw:∀ p:Nat,factorPrime p→w p=Nat.pow p (cleanLog p n)) : cleanLcmUpto n=weighted w n := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro logLaw law
  apply tableExists app (weighted w) (n+1)
  intro a ax; apply ax; intro b tf
  apply tableExists app cleanLcmUpto (n+1)
  intro c cx; apply cx; intro d tg
  exact deny (law a b c d n (cleanLcmUpto n) (weighted w n) (firstCell tf) (lastCell tf) (stepValue app n w hw tf) (firstCell tg) (lastCell tg) (stepsValue tg))
theorem productLog (n:Nat) : cleanLcmUpto n=weighted (fun p=>Nat.pow p (cleanLog p n)) n :=
  weightedEq n _ (fun _ _=>rfl)
theorem productFactorization (n:Nat) : cleanLcmUpto n=weighted (fun p=>Nat.pow p (cleanFactor (cleanLcmUpto n) p)) n :=
  weightedEq n _ (fun p hp=>congrArg (Nat.pow p) (factorLog n hp))
end Peanlib.LcmWeightedExact
#print axioms Peanlib.LcmWeightedExact.productLog
#print axioms Peanlib.LcmWeightedExact.productFactorization
