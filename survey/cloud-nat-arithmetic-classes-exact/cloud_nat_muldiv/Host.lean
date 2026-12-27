import Replay
import CleanClasses
import GraphHost
import Mathlib.Algebra.GroupWithZero.Nat
namespace Peanlib.CloudNatMulDiv
open Peanlib.Compare Peanlib.CloudCleanNatClasses
theorem exact : @MulDivCancelClass Nat monoidZero divCF where
 mul_div_cancel a b hb := ((ndivIff _ _ _).mp (Replay.exportedNegative a b hb)).symm
#print axioms exact
end Peanlib.CloudNatMulDiv
