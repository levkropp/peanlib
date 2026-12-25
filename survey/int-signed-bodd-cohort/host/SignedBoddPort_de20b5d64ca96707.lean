import IntBoddSupport
import Mathlib.Data.Int.Lemmas
import ModeqReplay_de20b5d64ca96707
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem sbodd_auto_int_bodd_neg : ∀ (m:Int), ibodd (-m)=ibodd m := by
  let F : ∀ m a b:Int, Int.ModEq m a b → Int.ModEq m (-a) (-b) := fun x0 x1 x2 => (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (modEqBridge (encode x0) (rawNeg (encode x1)) (rawNeg (encode x2)) (decode_encode x0) (neg_correct (encode x1) (decode_encode x1)) (neg_correct (encode x2) (decode_encode x2)))).mp (Replay_modeq_auto_de20b5d64ca96707.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg)
  intro m
  exact parityNegCF Replay_parity_auto_b08834f2b77d044a.exportedNegative F m

theorem sbodd_auto_int_bodd_negofnat : ∀ (n:Nat), ibodd (Int.negOfNat n)=ntest n 0 := by
  let F : ∀ m a b:Int, Int.ModEq m a b → Int.ModEq m (-a) (-b) := fun x0 x1 x2 => (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (modEqBridge (encode x0) (rawNeg (encode x1)) (rawNeg (encode x2)) (decode_encode x0) (neg_correct (encode x1) (decode_encode x1)) (neg_correct (encode x2) (decode_encode x2)))).mp (Replay_modeq_auto_de20b5d64ca96707.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg)
  intro n
  rw [negOfNatCF]
  exact parityNegCF Replay_parity_auto_b08834f2b77d044a.exportedNegative F (Int.ofNat n)
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.bodd_neg
  let t ← getConstInfo ``Peanlib.SignedBits.sbodd_auto_int_bodd_neg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bodd_neg"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbodd_auto_int_bodd_neg
  unless ax.isEmpty do throwError "Axioms in Int.bodd_neg: {ax}"
  logInfo "exact zero-axiom: Int.bodd_neg"
  let s ← getConstInfo ``Int.bodd_negOfNat
  let t ← getConstInfo ``Peanlib.SignedBits.sbodd_auto_int_bodd_negofnat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bodd_negOfNat"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbodd_auto_int_bodd_negofnat
  unless ax.isEmpty do throwError "Axioms in Int.bodd_negOfNat: {ax}"
  logInfo "exact zero-axiom: Int.bodd_negOfNat"
