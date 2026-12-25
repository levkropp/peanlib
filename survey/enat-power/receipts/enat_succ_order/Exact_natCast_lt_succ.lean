import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem natCast_lt_succ : ∀ {n : Nat}, (n : ENat) < (n : ENat) + ((1 : Nat) : ENat) := by
  intro n
  exact (castLT n (n+1)).mpr ((Replay.arithmetic n n).2.mpr (Nat.le_refl n))
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.natCast_lt_succ
