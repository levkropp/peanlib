import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.NatAbs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Int.AbsoluteValue
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Parity
import IntMagnitudeBridge
import MagnitudeReplay_04fec75bf05d4df7
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem magnitude_auto_int_sign_mul_self_eq_abs : ∀ (x0:Int), (((Int.sign x0) * x0) = (iabs x0)) := by
  intro x0
  cases x0 with
  | ofNat m0 =>
    cases m0 with
    | zero =>
        have H := Replay_magnitude_auto_04fec75bf05d4df7.exportedNegative 0
        have N0 : ((0:Nat) + (0:Nat)) = ((0:Nat) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun p0 _ => no p0)
        have N1 : ((0:Nat) + (0:Nat)) = ((0:Nat) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun p1 _ => no p1))
        apply Decidable.byContradiction
        intro no
        exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun p2 _ => no ((eqBridge (Code.mk (((0:Nat) * (0:Nat)) + ((0:Nat) * (0:Nat))) (((0:Nat) * (0:Nat)) + ((0:Nat) * (0:Nat)))) (Code.mk (0:Nat) (0:Nat)) (mul_correct (Code.mk (0:Nat) (0:Nat)) (Code.mk (0:Nat) (0:Nat)) (signZero (Code.mk (0:Nat) (0:Nat)) (natCode_correct (0:Nat)) N0) (natCode_correct (0:Nat))) (absPos (Code.mk (0:Nat) (0:Nat)) (0:Nat) (natCode_correct (0:Nat)) N1)).mp p2))))
    | succ u0 =>
      cases u0 with
      | zero =>
          have H := Replay_magnitude_auto_04fec75bf05d4df7.exportedNegative 0
          have N0 : ((1:Nat) + (0:Nat)) = ((0:Nat) + (Nat.succ (0:Nat))) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun p3 _ => no p3))))
          have N1 : ((1:Nat) + (0:Nat)) = ((0:Nat) + (1:Nat)) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun p4 _ => no p4)))))
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun p5 _ => no ((eqBridge (Code.mk (((1:Nat) * (1:Nat)) + ((0:Nat) * (0:Nat))) (((0:Nat) * (1:Nat)) + ((1:Nat) * (0:Nat)))) (Code.mk (1:Nat) (0:Nat)) (mul_correct (Code.mk (1:Nat) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (signPos (Code.mk (1:Nat) (0:Nat)) (0:Nat) (natCode_correct (1:Nat)) N0) (natCode_correct (1:Nat))) (absPos (Code.mk (1:Nat) (0:Nat)) (1:Nat) (natCode_correct (1:Nat)) N1)).mp p5)))))))
      | succ k0 =>
          have H := Replay_magnitude_auto_04fec75bf05d4df7.exportedNegative k0
          have N0 : ((Nat.succ (Nat.succ k0)) + (0:Nat)) = ((0:Nat) + (Nat.succ ((1:Nat) + k0))) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun p9 _ => no p9))))))))))
          have N1 : ((Nat.succ (Nat.succ k0)) + (0:Nat)) = ((0:Nat) + ((2:Nat) + k0)) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun p10 _ => no p10)))))))))))
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun p11 _ => no ((eqBridge (Code.mk (((1:Nat) * (Nat.succ (Nat.succ k0))) + ((0:Nat) * (0:Nat))) (((0:Nat) * (Nat.succ (Nat.succ k0))) + ((1:Nat) * (0:Nat)))) (Code.mk ((2:Nat) + k0) (0:Nat)) (mul_correct (Code.mk (1:Nat) (0:Nat)) (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) (signPos (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) ((1:Nat) + k0) (natCode_correct (Nat.succ (Nat.succ k0))) N0) (natCode_correct (Nat.succ (Nat.succ k0)))) (absPos (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) ((2:Nat) + k0) (natCode_correct (Nat.succ (Nat.succ k0))) N1)).mp p11)))))))))))))
  | negSucc m0 =>
    cases m0 with
    | zero =>
        have H := Replay_magnitude_auto_04fec75bf05d4df7.exportedNegative 0
        have N0 : ((0:Nat) + (Nat.succ (0:Nat))) = ((1:Nat) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun p6 _ => no p6)))))))
        have N1 : ((0:Nat) + (1:Nat)) = ((1:Nat) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun p7 _ => no p7))))))))
        apply Decidable.byContradiction
        intro no
        exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun p8 _ => no ((eqBridge (Code.mk (((0:Nat) * (0:Nat)) + ((1:Nat) * (1:Nat))) (((1:Nat) * (0:Nat)) + ((0:Nat) * (1:Nat)))) (Code.mk (1:Nat) (0:Nat)) (mul_correct (Code.mk (0:Nat) (1:Nat)) (Code.mk (0:Nat) (1:Nat)) (signNeg (Code.mk (0:Nat) (1:Nat)) (0:Nat) (neg_correct _ (natCode_correct (1:Nat))) N0) (neg_correct _ (natCode_correct (1:Nat)))) (absNeg (Code.mk (0:Nat) (1:Nat)) (1:Nat) (neg_correct _ (natCode_correct (1:Nat))) N1)).mp p8))))))))))
    | succ k0 =>
        have H := Replay_magnitude_auto_04fec75bf05d4df7.exportedNegative k0
        have N0 : ((0:Nat) + (Nat.succ ((1:Nat) + k0))) = ((Nat.succ (Nat.succ k0)) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun p12 _ => no p12)))))))))))))
        have N1 : ((0:Nat) + ((2:Nat) + k0)) = ((Nat.succ (Nat.succ k0)) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun p13 _ => no p13))))))))))))))
        apply Decidable.byContradiction
        intro no
        exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => no ((eqBridge (Code.mk (((0:Nat) * (0:Nat)) + ((1:Nat) * (Nat.succ (Nat.succ k0)))) (((1:Nat) * (0:Nat)) + ((0:Nat) * (Nat.succ (Nat.succ k0))))) (Code.mk ((2:Nat) + k0) (0:Nat)) (mul_correct (Code.mk (0:Nat) (1:Nat)) (Code.mk (0:Nat) (Nat.succ (Nat.succ k0))) (signNeg (Code.mk (0:Nat) (Nat.succ (Nat.succ k0))) ((1:Nat) + k0) (neg_correct _ (natCode_correct (Nat.succ (Nat.succ k0)))) N0) (neg_correct _ (natCode_correct (Nat.succ (Nat.succ k0))))) (absNeg (Code.mk (0:Nat) (Nat.succ (Nat.succ k0))) ((2:Nat) + k0) (neg_correct _ (natCode_correct (Nat.succ (Nat.succ k0)))) N1)).mp tail13)))))))))))))))

theorem magnitude_auto_int_sign_mul_self_eq_natabs : ∀ (x0:Int), (((Int.sign x0) * x0) = (Int.ofNat (Int.natAbs x0))) := by
  intro x0
  cases x0 with
  | ofNat m0 =>
    cases m0 with
    | zero =>
        have H := Replay_magnitude_auto_04fec75bf05d4df7.exportedNegative 0
        have N0 : ((0:Nat) + (0:Nat)) = ((0:Nat) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun p0 _ => no p0)
        have N1 : ((0:Nat) + (0:Nat)) = ((0:Nat) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun p1 _ => no p1))
        apply Decidable.byContradiction
        intro no
        exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun p2 _ => no ((eqBridge (Code.mk (((0:Nat) * (0:Nat)) + ((0:Nat) * (0:Nat))) (((0:Nat) * (0:Nat)) + ((0:Nat) * (0:Nat)))) (Code.mk (0:Nat) (0:Nat)) (mul_correct (Code.mk (0:Nat) (0:Nat)) (Code.mk (0:Nat) (0:Nat)) (signZero (Code.mk (0:Nat) (0:Nat)) (natCode_correct (0:Nat)) N0) (natCode_correct (0:Nat))) (natCastVal (Int.natAbs ((0:Nat):Int)) (magnitudePos (Code.mk (0:Nat) (0:Nat)) (0:Nat) (natCode_correct (0:Nat)) N1))).mp p2))))
    | succ u0 =>
      cases u0 with
      | zero =>
          have H := Replay_magnitude_auto_04fec75bf05d4df7.exportedNegative 0
          have N0 : ((1:Nat) + (0:Nat)) = ((0:Nat) + (Nat.succ (0:Nat))) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun p3 _ => no p3))))
          have N1 : ((1:Nat) + (0:Nat)) = ((0:Nat) + (1:Nat)) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun p4 _ => no p4)))))
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun p5 _ => no ((eqBridge (Code.mk (((1:Nat) * (1:Nat)) + ((0:Nat) * (0:Nat))) (((0:Nat) * (1:Nat)) + ((1:Nat) * (0:Nat)))) (Code.mk (1:Nat) (0:Nat)) (mul_correct (Code.mk (1:Nat) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (signPos (Code.mk (1:Nat) (0:Nat)) (0:Nat) (natCode_correct (1:Nat)) N0) (natCode_correct (1:Nat))) (natCastVal (Int.natAbs ((1:Nat):Int)) (magnitudePos (Code.mk (1:Nat) (0:Nat)) (1:Nat) (natCode_correct (1:Nat)) N1))).mp p5)))))))
      | succ k0 =>
          have H := Replay_magnitude_auto_04fec75bf05d4df7.exportedNegative k0
          have N0 : ((Nat.succ (Nat.succ k0)) + (0:Nat)) = ((0:Nat) + (Nat.succ ((1:Nat) + k0))) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun p9 _ => no p9))))))))))
          have N1 : ((Nat.succ (Nat.succ k0)) + (0:Nat)) = ((0:Nat) + ((2:Nat) + k0)) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun p10 _ => no p10)))))))))))
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun p11 _ => no ((eqBridge (Code.mk (((1:Nat) * (Nat.succ (Nat.succ k0))) + ((0:Nat) * (0:Nat))) (((0:Nat) * (Nat.succ (Nat.succ k0))) + ((1:Nat) * (0:Nat)))) (Code.mk ((2:Nat) + k0) (0:Nat)) (mul_correct (Code.mk (1:Nat) (0:Nat)) (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) (signPos (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) ((1:Nat) + k0) (natCode_correct (Nat.succ (Nat.succ k0))) N0) (natCode_correct (Nat.succ (Nat.succ k0)))) (natCastVal (Int.natAbs ((Nat.succ (Nat.succ k0)):Int)) (magnitudePos (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) ((2:Nat) + k0) (natCode_correct (Nat.succ (Nat.succ k0))) N1))).mp p11)))))))))))))
  | negSucc m0 =>
    cases m0 with
    | zero =>
        have H := Replay_magnitude_auto_04fec75bf05d4df7.exportedNegative 0
        have N0 : ((0:Nat) + (Nat.succ (0:Nat))) = ((1:Nat) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun p6 _ => no p6)))))))
        have N1 : ((0:Nat) + (1:Nat)) = ((1:Nat) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun p7 _ => no p7))))))))
        apply Decidable.byContradiction
        intro no
        exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun p8 _ => no ((eqBridge (Code.mk (((0:Nat) * (0:Nat)) + ((1:Nat) * (1:Nat))) (((1:Nat) * (0:Nat)) + ((0:Nat) * (1:Nat)))) (Code.mk (1:Nat) (0:Nat)) (mul_correct (Code.mk (0:Nat) (1:Nat)) (Code.mk (0:Nat) (1:Nat)) (signNeg (Code.mk (0:Nat) (1:Nat)) (0:Nat) (neg_correct _ (natCode_correct (1:Nat))) N0) (neg_correct _ (natCode_correct (1:Nat)))) (natCastVal (Int.natAbs (-((1:Nat):Int))) (magnitudeNeg (Code.mk (0:Nat) (1:Nat)) (1:Nat) (neg_correct _ (natCode_correct (1:Nat))) N1))).mp p8))))))))))
    | succ k0 =>
        have H := Replay_magnitude_auto_04fec75bf05d4df7.exportedNegative k0
        have N0 : ((0:Nat) + (Nat.succ ((1:Nat) + k0))) = ((Nat.succ (Nat.succ k0)) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun p12 _ => no p12)))))))))))))
        have N1 : ((0:Nat) + ((2:Nat) + k0)) = ((Nat.succ (Nat.succ k0)) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun p13 _ => no p13))))))))))))))
        apply Decidable.byContradiction
        intro no
        exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => no ((eqBridge (Code.mk (((0:Nat) * (0:Nat)) + ((1:Nat) * (Nat.succ (Nat.succ k0)))) (((1:Nat) * (0:Nat)) + ((0:Nat) * (Nat.succ (Nat.succ k0))))) (Code.mk ((2:Nat) + k0) (0:Nat)) (mul_correct (Code.mk (0:Nat) (1:Nat)) (Code.mk (0:Nat) (Nat.succ (Nat.succ k0))) (signNeg (Code.mk (0:Nat) (Nat.succ (Nat.succ k0))) ((1:Nat) + k0) (neg_correct _ (natCode_correct (Nat.succ (Nat.succ k0)))) N0) (neg_correct _ (natCode_correct (Nat.succ (Nat.succ k0))))) (natCastVal (Int.natAbs (-((Nat.succ (Nat.succ k0)):Int))) (magnitudeNeg (Code.mk (0:Nat) (Nat.succ (Nat.succ k0))) ((2:Nat) + k0) (neg_correct _ (natCode_correct (Nat.succ (Nat.succ k0)))) N1))).mp tail13)))))))))))))))
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.sign_mul_self_eq_abs
  let t ← getConstInfo ``Peanlib.SignedMagnitude.magnitude_auto_int_sign_mul_self_eq_abs
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.sign_mul_self_eq_abs"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.magnitude_auto_int_sign_mul_self_eq_abs
  unless ax.isEmpty do throwError "Axioms in Int.sign_mul_self_eq_abs: {ax}"
  logInfo "exact zero-axiom: Int.sign_mul_self_eq_abs"
  let s ← getConstInfo ``Int.sign_mul_self_eq_natAbs
  let t ← getConstInfo ``Peanlib.SignedMagnitude.magnitude_auto_int_sign_mul_self_eq_natabs
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.sign_mul_self_eq_natAbs"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.magnitude_auto_int_sign_mul_self_eq_natabs
  unless ax.isEmpty do throwError "Axioms in Int.sign_mul_self_eq_natAbs: {ax}"
  logInfo "exact zero-axiom: Int.sign_mul_self_eq_natAbs"
