import IntBoddSupport
import Mathlib.Data.Int.Lemmas
import ModeqReplay_296e36505d13716f
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem sbodd_auto_int_bodd_subnatnat : ∀ (m n:Nat), ibodd (Int.subNatNat m n)=xor (ntest m 0) (ntest n 0) := by
  let F : ∀ m a b c d:Int, Int.ModEq m a b → Int.ModEq m c d → Int.ModEq m (a-c) (b-d) := fun x0 x1 x2 x3 x4 => (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (congrImp (modEqBridge (encode x0) (encode x3) (encode x4) (decode_encode x0) (decode_encode x3) (decode_encode x4)) (modEqBridge (encode x0) (rawAdd (encode x1) (rawNeg (encode x3))) (rawAdd (encode x2) (rawNeg (encode x4))) (decode_encode x0) (add_correct (encode x1) (rawNeg (encode x3)) (decode_encode x1) (neg_correct (encode x3) (decode_encode x3))) (add_correct (encode x2) (rawNeg (encode x4)) (decode_encode x2) (neg_correct (encode x4) (decode_encode x4)))))).mp (Replay_modeq_auto_296e36505d13716f.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg (encode x4).pos (encode x4).neg)
  intro m n
  rw [subNatNatCF]
  exact paritySubCF Replay_parity_auto_b08834f2b77d044a.exportedNegative F (Int.ofNat m) (Int.ofNat n)
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.bodd_subNatNat
  let t ← getConstInfo ``Peanlib.SignedBits.sbodd_auto_int_bodd_subnatnat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bodd_subNatNat"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbodd_auto_int_bodd_subnatnat
  unless ax.isEmpty do throwError "Axioms in Int.bodd_subNatNat: {ax}"
  logInfo "exact zero-axiom: Int.bodd_subNatNat"
