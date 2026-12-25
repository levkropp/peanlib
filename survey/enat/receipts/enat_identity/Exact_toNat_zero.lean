import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem toNat_zero : ENat.toNat ((0 : Nat) : ENat) = 0 := by
  exact Replay.arithmetic 0
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.toNat_zero
