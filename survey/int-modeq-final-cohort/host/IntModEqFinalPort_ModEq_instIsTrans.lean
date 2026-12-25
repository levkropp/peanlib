import IntGcdSupport
import IntModEqFinalReplay_mod_eq_iff_remainders
import IntModEqFinalReplay_lcm_of_coprime
import ModeqReplay_66b9e12ed291658a
import ModeqReplay_8c41087a147d475c
import GcdIntReplay_3df982177d5d46d1
import Lean.Util.CollectAxioms
namespace Peanlib.IntModEqFinalPort
open Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.SignedMagnitude Peanlib.Compare
theorem ModEq_instIsTrans (n:Int) : IsTrans Int (Int.ModEq n) :=
  by
    refine ⟨fun a b c h k=>?_⟩
    exact ((congrImp (modEqBridge (encode n) (encode a) (encode b) (decode_encode n) (decode_encode a) (decode_encode b)) (congrImp (modEqBridge (encode n) (encode b) (encode c) (decode_encode n) (decode_encode b) (decode_encode c)) (modEqBridge (encode n) (encode a) (encode c) (decode_encode n) (decode_encode a) (decode_encode c)))).mp (Replay_modeq_auto_66b9e12ed291658a.exportedNegative (encode n).pos (encode n).neg (encode a).pos (encode a).neg (encode b).pos (encode b).neg (encode c).pos (encode c).neg)) h k
end Peanlib.IntModEqFinalPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.instIsTrans
  let t ← getConstInfo ``Peanlib.IntModEqFinalPort.ModEq_instIsTrans
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ModEq.instIsTrans"
  let ax ← collectAxioms ``Peanlib.IntModEqFinalPort.ModEq_instIsTrans
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.instIsTrans: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.instIsTrans"
