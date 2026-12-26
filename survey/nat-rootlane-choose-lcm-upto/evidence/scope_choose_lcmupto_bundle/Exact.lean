import Replay
import ChooseView
namespace Peanlib.ChooseLcmExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.LcmUptoView Peanlib.PrimorialChooseView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem chooseDvd {n k:Nat} (h:k≤n) : chooseNat n k∣cleanLcmUpto n := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app law
  apply tableExists app cleanLcmUpto (n+1)
  intro a ax; apply ax; intro b tf
  exact deny ((nDvdIff _ _).mp (law a b n (cleanLcmUpto n) k (chooseNat n k) ((nLeIff _ _).mpr h) (chooseWitness app n k) (firstCell tf) (lastCell tf) (stepsValue tf)))
end Peanlib.ChooseLcmExact
#print axioms Peanlib.ChooseLcmExact.chooseDvd
