import IntBoddSupport
import Mathlib.Data.Int.Lemmas
import ModeqReplay_89db5769f79d04b3
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem sbodd_auto_int_bodd_add : ∀ (m n:Int), ibodd (m+n)=xor (ibodd m) (ibodd n) := by
  let F : ∀ m a b c d:Int, Int.ModEq m a b → Int.ModEq m c d → Int.ModEq m (a+c) (b+d) := fun x0 x1 x2 x3 x4 => (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (congrImp (modEqBridge (encode x0) (encode x3) (encode x4) (decode_encode x0) (decode_encode x3) (decode_encode x4)) (modEqBridge (encode x0) (rawAdd (encode x1) (encode x3)) (rawAdd (encode x2) (encode x4)) (decode_encode x0) (add_correct (encode x1) (encode x3) (decode_encode x1) (decode_encode x3)) (add_correct (encode x2) (encode x4) (decode_encode x2) (decode_encode x4))))).mp (Replay_modeq_auto_89db5769f79d04b3.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg (encode x4).pos (encode x4).neg)
  intro m n
  exact parityAddCF Replay_parity_auto_b08834f2b77d044a.exportedNegative F m n
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.bodd_add
  let t ← getConstInfo ``Peanlib.SignedBits.sbodd_auto_int_bodd_add
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bodd_add"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbodd_auto_int_bodd_add
  unless ax.isEmpty do throwError "Axioms in Int.bodd_add: {ax}"
  logInfo "exact zero-axiom: Int.bodd_add"
