import MultiplicityBridge
import MultReplay
namespace Peanlib.PadicMultiplicityBridge
open Peanlib.Compare
set_option maxRecDepth 16384
theorem totalChecked : PowerTotal := Replay.exportedNegative
theorem coded : CodedTarget := by
  intro p n e f hp hn hm hv
  exact Decidable.byContradiction (fun no => MultReplay.exportedNegative (fun h _ => no (h p n e f hp hn hm hv)))
theorem fullEquivalence : RawTarget ↔ CodedTarget := fullIff totalChecked
theorem rawToCoded : RawTarget → CodedTarget := fullEquivalence.mp
theorem verifiedCodedToRaw : CodedTarget → RawTarget := fullEquivalence.mpr
theorem original : ∀ {p n : Nat}, p ≠ 1 → n ≠ 0 → padicValNat p n = multiplicity p n :=
  verifiedCodedToRaw coded
end Peanlib.PadicMultiplicityBridge
#print axioms Peanlib.PadicMultiplicityBridge.totalChecked
#print axioms Peanlib.PadicMultiplicityBridge.coded
#print axioms Peanlib.PadicMultiplicityBridge.fullEquivalence
#print axioms Peanlib.PadicMultiplicityBridge.rawToCoded
#print axioms Peanlib.PadicMultiplicityBridge.verifiedCodedToRaw
#print axioms Peanlib.PadicMultiplicityBridge.original

