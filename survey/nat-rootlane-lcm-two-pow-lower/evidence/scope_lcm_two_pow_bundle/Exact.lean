import Replay
import PowerView
namespace Peanlib.LcmLowerExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.LcmUptoView Peanlib.LcmPowerView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem twoPowLower (n:Nat) : Nat.pow 2 n≤(n+1)*cleanLcmUpto n := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app law
  apply tableExists app cleanLcmUpto (n+1)
  intro a ax; apply ax; intro b tf
  exact deny ((nLeIff _ _).mp (law a b n (cleanLcmUpto n) (Nat.pow 2 n) (firstCell tf) (lastCell tf) (stepsValue tf) (powerWitness app 2 n)))
end Peanlib.LcmLowerExact
#print axioms Peanlib.LcmLowerExact.twoPowLower
