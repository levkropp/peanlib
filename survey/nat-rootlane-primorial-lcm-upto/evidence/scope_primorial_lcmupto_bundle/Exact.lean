import Replay
import PrimorialView
import LcmView
namespace Peanlib.PrimorialLcmExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialView Peanlib.LcmUptoView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem primorialDvd (n:Nat) : cleanPrimorial n∣cleanLcmUpto n := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app law
  apply tableExists app cleanPrimorial (n+1)
  intro a ax; apply ax; intro b tf
  apply tableExists app cleanLcmUpto (n+1)
  intro c cx; apply cx; intro e tg
  exact deny ((nDvdIff _ _).mp (law a b c e n (cleanPrimorial n) (cleanLcmUpto n) (firstCell tf) (lastCell tf) (stepLaw tf) (firstCell tg) (lastCell tg) (stepsValue tg)))
end Peanlib.PrimorialLcmExact
#print axioms Peanlib.PrimorialLcmExact.primorialDvd
