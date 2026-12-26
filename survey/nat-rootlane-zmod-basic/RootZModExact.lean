import ZModIntArithSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.RootZModExact
open Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem valZero : ∀ {n : Nat} (a : ZMod n), a.val = 0 ↔ a = zzero n := by
  intro n a
  exact valZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n a
end Peanlib.RootZModExact
#print axioms Peanlib.RootZModExact.valZero
