import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem toNat_one : ENat.toNat ((1 : Nat) : ENat) = 1 := by
  exact Replay.arithmetic 1
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.toNat_one
