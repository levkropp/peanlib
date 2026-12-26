import Replay
import FacView
namespace Peanlib.LcmMemberExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.LcmUptoView Peanlib.LcmFacView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem primeDvdIff (n p:Nat) (hp:factorPrime p) : p∣cleanLcmUpto n↔p≤n := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app more; apply more; intro mem pos
  apply tableExists app cleanLcmUpto (n+1)
  intro a ax; apply ax; intro b tf
  exact deny ((nBiIff (nDvdIff _ _) (nLeIff _ _)).mp (mem p a b n (cleanLcmUpto n) (primePAFromValue _ hp) (firstCell tf) (lastCell tf) (stepsValue tf)))
theorem lcmPos (n:Nat) : 0<cleanLcmUpto n := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app more; apply more; intro mem pos
  apply tableExists app cleanLcmUpto (n+1)
  intro a ax; apply ax; intro b tf
  exact deny ((nLtIff _ _).mp (pos a b n (cleanLcmUpto n) (facNat n) (firstCell tf) (lastCell tf) (stepsValue tf) (facWitness app n)))
theorem lcmNonzero (n:Nat) : cleanLcmUpto n≠0 := Nat.ne_of_gt (lcmPos n)
end Peanlib.LcmMemberExact
#print axioms Peanlib.LcmMemberExact.primeDvdIff
#print axioms Peanlib.LcmMemberExact.lcmPos
