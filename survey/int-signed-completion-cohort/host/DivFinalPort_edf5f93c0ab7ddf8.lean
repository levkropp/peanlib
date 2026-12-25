import DivFinalSupport
import DivFinalReplay_edf5f93c0ab7ddf8
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divfinal_auto_int_dvd_div_of_mul_dvd (a b c:Int) : a*b ∣ c → b ∣ c/a := by
  intro hd
  have hgraph : c=a*(c/a) := edivExact a c (dvdMulLeftCF hd)
  have hz : a=0 → c/a=0 := by
    intro h; subst a; exact divZero c
  have g := (eqBridge (encode c) (rawMul (encode a) (encode (c/a))) (decode_encode c) (mul_correct _ _ (decode_encode a) (decode_encode (c/a)))).mpr hgraph
  have z := (congrImp (eqBridge (encode a) (natCode 0) (decode_encode a) (natCode_correct 0)) (eqBridge (encode (c/a)) (natCode 0) (decode_encode (c/a)) (natCode_correct 0))).mpr hz
  have h := (dvdBridge (rawMul (encode a) (encode b)) (encode c) (mul_correct _ _ (decode_encode a) (decode_encode b)) (decode_encode c)).mpr hd
  exact (dvdBridge (encode b) (encode (c/a)) (decode_encode b) (decode_encode (c/a))).mp
    (Replay_divfinal_auto_edf5f93c0ab7ddf8.exportedNegative (encode a).pos (encode a).neg (encode b).pos (encode b).neg (encode c).pos (encode c).neg (encode (c/a)).pos (encode (c/a)).neg g z h)
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.dvd_div_of_mul_dvd
  let t ← getConstInfo ``Peanlib.SignedDiv.divfinal_auto_int_dvd_div_of_mul_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.dvd_div_of_mul_dvd"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divfinal_auto_int_dvd_div_of_mul_dvd
  unless ax.isEmpty do throwError "Axioms in Int.dvd_div_of_mul_dvd: {ax}"
  logInfo "exact zero-axiom: Int.dvd_div_of_mul_dvd"
