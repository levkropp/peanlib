import Replay
import GraphHost
import Mathlib.Algebra.Order.Group.Nat
namespace Peanlib.CloudNatOrderedSub
open Peanlib.Compare
theorem exact : OrderedSub Nat where
 tsub_le_iff_right a b c := by
  have h := Replay.exportedNegative a b c (a-b) ((nsubIff _ _ _).mpr rfl)
  constructor
  · intro hle
    exact Stable.take (fun no=>h (fun l _=>no ((nleIff _ _).mp (l ((nleIff _ _).mpr hle)))))
  · intro hle
    exact Stable.take (fun no=>h (fun _ r=>no ((nleIff _ _).mp (r ((nleIff _ _).mpr hle)))))
#print axioms exact
end Peanlib.CloudNatOrderedSub
