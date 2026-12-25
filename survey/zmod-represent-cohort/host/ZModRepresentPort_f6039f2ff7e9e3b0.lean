import ZModRepresentSupport
import Mathlib.Data.Int.Lemmas
import ZModMinAbsReplay_f6039f2ff7e9e3b0
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zrep_auto_zmod_natabs_min_of_le_div_two : ∀ (n:Nat) (x y:Int), zint n x=zint n y→x.natAbs≤n/2→x.natAbs≤y.natAbs := by
  exact zmodNatAbsMinCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.natAbs_min_of_le_div_two
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_natabs_min_of_le_div_two
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natAbs_min_of_le_div_two"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_natabs_min_of_le_div_two
  unless ax.isEmpty do throwError "Axioms in ZMod.natAbs_min_of_le_div_two: {ax}"
  logInfo "exact zero-axiom: ZMod.natAbs_min_of_le_div_two"
