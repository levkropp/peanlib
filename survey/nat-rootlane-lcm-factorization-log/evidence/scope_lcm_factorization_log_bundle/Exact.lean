import Replay
import ValLcmView
namespace Peanlib.LcmFactorizationExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.LcmUptoView Peanlib.LcmValNative
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem factorizationLog (n:Nat) {p:Nat} (hp:factorPrime p) : cleanFactor (cleanLcmUpto n) p=cleanLog p n := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app law
  apply tableExists app cleanLcmUpto (n+1)
  intro a ax; apply ax; intro b tf
  exact deny (law p a b n (cleanLcmUpto n) (cleanLog p n) (cleanFactor (cleanLcmUpto n) p) (primePAFromValue _ hp) (firstCell tf) (lastCell tf) (stepsValue tf) (logWitness app p n) (valWitness app p (cleanLcmUpto n) hp))
end Peanlib.LcmFactorizationExact
#print axioms Peanlib.LcmFactorizationExact.factorizationLog
