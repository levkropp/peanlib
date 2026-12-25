import IntGcdSupport
import IntModEqFinalReplay_mod_eq_iff_remainders
import IntModEqFinalReplay_lcm_of_coprime
import ModeqReplay_66b9e12ed291658a
import ModeqReplay_8c41087a147d475c
import GcdIntReplay_3df982177d5d46d1
import Lean.Util.CollectAxioms
namespace Peanlib.IntModEqFinalPort
open Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.SignedMagnitude Peanlib.Compare
theorem ModEq_instRefl (n:Int) : Std.Refl (Int.ModEq n) :=
  by
    refine ⟨fun x=>?_⟩
    exact (modEqBridge (encode n) (encode x) (encode x) (decode_encode n) (decode_encode x) (decode_encode x)).mp (Replay_modeq_auto_8c41087a147d475c.exportedNegative (encode n).pos (encode n).neg (encode x).pos (encode x).neg)
end Peanlib.IntModEqFinalPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.instRefl
  let t ← getConstInfo ``Peanlib.IntModEqFinalPort.ModEq_instRefl
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ModEq.instRefl"
  let ax ← collectAxioms ``Peanlib.IntModEqFinalPort.ModEq_instRefl
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.instRefl: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.instRefl"
