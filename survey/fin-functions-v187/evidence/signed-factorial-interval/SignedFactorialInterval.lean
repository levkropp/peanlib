import Replay
import SignedFactorialSupport
namespace Peanlib.SignedFactorialInterval
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cert : Bundle := Replay.exportedNegative

theorem magDivides (n:Int)(k:Nat) : facNat k∣magRec n k := by
  apply Stable.take
  intro deny;apply cert;intro app law
  exact deny ((nDvdIff _ _).mp (law (spos n) (sneg n) k (facNat k) (magRec n k) (facWitness app k) (magWitness app n k)))

theorem exact_factorial_coe_dvd_prod (k:Nat)(n:Int) : Int.ofNat (facNat k)∣prodRange n k :=
  signedDvdFromMag (z:=prodRange n k) ((prodMagnitude n k).symm ▸ magDivides n k)
end Peanlib.SignedFactorialInterval
#print axioms Peanlib.SignedFactorialInterval.cert
#print axioms Peanlib.SignedFactorialInterval.magDivides
#print axioms Peanlib.SignedFactorialInterval.exact_factorial_coe_dvd_prod
