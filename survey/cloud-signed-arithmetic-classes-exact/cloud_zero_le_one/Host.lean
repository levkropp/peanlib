import Replay
import SignedClassHost
import Mathlib.Algebra.Order.ZeroLEOne
namespace Peanlib.CloudZeroLEOne
open Peanlib.SignedEncoding Peanlib.Compare
theorem exactNat : ZeroLEOneClass Nat := ⟨(nleIff 0 1).mp Replay.exportedNegative⟩
theorem exactInt : @ZeroLEOneClass Int ⟨Int.ofNat 0⟩ ⟨Int.ofNat 1⟩ Int.instLEInt := ⟨(Peanlib.SignedClassHost.sLeIff (natCode 0) (natCode 1)).mp Replay.exportedNegative⟩
#print axioms exactNat
#print axioms exactInt
end Peanlib.CloudZeroLEOne
