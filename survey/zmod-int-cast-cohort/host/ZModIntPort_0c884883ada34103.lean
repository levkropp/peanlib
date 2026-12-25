import ZModIntSupport
import Mathlib.Data.Int.Lemmas
import ModeqReplay_0c884883ada34103
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.ZModBridge
theorem zmodint_auto_zmod_intcast_eq_intcast_iff_dvd_sub : ∀ (a b:Int) (c:Nat), zint c a=zint c b ↔ (c:Int)∣b-a := by
  intro a b c
  let F : ∀ x0 x1 x2:Int, Int.ModEq x0 x1 x2 ↔ x0∣x2-x1 := fun x0 x1 x2 => (stableIffBridge (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (dvdBridge (encode x0) (rawAdd (encode x2) (rawNeg (encode x1))) (decode_encode x0) (add_correct (encode x2) (rawNeg (encode x1)) (decode_encode x2) (neg_correct (encode x1) (decode_encode x1)))) (stableModEq x0 x1 x2) (stableDvd x0 (x2 - x1))).mp (Replay_modeq_auto_0c884883ada34103.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg)
  exact (signedCastEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative c a b).trans (F c a b)
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.intCast_eq_intCast_iff_dvd_sub
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_eq_intcast_iff_dvd_sub
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_eq_intCast_iff_dvd_sub"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_eq_intcast_iff_dvd_sub
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_eq_intCast_iff_dvd_sub: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_eq_intCast_iff_dvd_sub"
