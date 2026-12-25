import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem epow_natCast : ∀ {x : ENat} {y : Nat}, epow x (y : ENat) = npow x y := by
  intro x y
  exact injectCode (Replay.arithmetic (code (npow x y)))
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.epow_natCast
