import Replay
import SmoothCardBound
namespace Peanlib.SmoothCardBound
open Peanlib.ScopeListSum Peanlib.SmoothFilterPilot Peanlib.SmoothSubsetView
theorem smoothCardBoundExact : ∀ N k:Nat, (smoothList N k).length ≤ Nat.pow 2 (pBelow k).length * N.sqrt := by
  intro N k
  apply Decidable.byContradiction
  intro no
  apply Replay.exportedNegative
  intro dec rest; apply rest; intro sf rest; apply rest
  intro root rest; apply rest; intro rank rest; apply rest
  intro unique rest; apply rest; intro app inj
  exact no (cardinalityPA app inj (encode dec root rank N k) (encodeInject dec root rank unique sf N k))
end Peanlib.SmoothCardBound
#print axioms Peanlib.SmoothCardBound.smoothCardBoundExact
