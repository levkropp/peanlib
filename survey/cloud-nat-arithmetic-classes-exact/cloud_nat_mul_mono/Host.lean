import Replay
import GraphHost
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
namespace Peanlib.CloudNatMulMono
open Peanlib.Compare
theorem exact : MulLeftMono Nat where
 elim := fun c a b h => (nleIff _ _).mp (Replay.exportedNegative a b c ((nleIff _ _).mpr h))
#print axioms exact
end Peanlib.CloudNatMulMono
