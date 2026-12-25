import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem natCast_mul : ∀ (m n : Nat), ((Nat.mul m n : Nat) : ENat) = emul (m : ENat) (n : ENat) := by
  intro m n
  exact injectCode (Replay.arithmetic m n)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.natCast_mul
