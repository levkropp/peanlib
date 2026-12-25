import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem toNat_top : type_of% @ENat.toNat_top := by
  exact Replay.arithmetic 0
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.toNat_top
