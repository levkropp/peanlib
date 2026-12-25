import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Int.Order.Basic
import IntAutoSemantic
import AutoReplay_35cc4f68954e9be1
import Lean.Util.CollectAxioms

namespace Peanlib.SignedEncoding
theorem signed_auto_int_eq_one_or_neg_one_of_mul_eq_neg_one__prime (x0:Int) (x1:Int) : (((x0 * x1) = (-(1 : Int))) → (((x0 = (1 : Int)) ∧ (x1 = (-(1 : Int)))) ∨ ((x0 = (-(1 : Int))) ∧ (x1 = (1 : Int))))) := by
  cases x0 with
  | ofNat m0 =>
    cases m0 with
    | zero =>
      cases x1 with
      | ofNat m1 =>
        cases m1 with
        | zero =>
          have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 0
          apply Decidable.byContradiction
          intro no
          exact H (fun p0 _ => no ((impBridge (eqBridge (rawMul (natCode (0)) (natCode (0))) (rawNeg (natCode 1)) (mul_correct (natCode (0)) (natCode (0)) (natCode_correct (0)) (natCode_correct (0))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (0)) (natCode 1) (natCode_correct (0)) (natCode_correct 1)) (eqBridge (natCode (0)) (rawNeg (natCode 1)) (natCode_correct (0)) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (0)) (rawNeg (natCode 1)) (natCode_correct (0)) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (0)) (natCode 1) (natCode_correct (0)) (natCode_correct 1))))).mp p0))
        | succ u1 =>
          cases u1 with
          | zero =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 0
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun p1 _ => no ((impBridge (eqBridge (rawMul (natCode (0)) (natCode (1))) (rawNeg (natCode 1)) (mul_correct (natCode (0)) (natCode (1)) (natCode_correct (0)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (0)) (natCode 1) (natCode_correct (0)) (natCode_correct 1)) (eqBridge (natCode (1)) (rawNeg (natCode 1)) (natCode_correct (1)) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (0)) (rawNeg (natCode 1)) (natCode_correct (0)) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (1)) (natCode 1) (natCode_correct (1)) (natCode_correct 1))))).mp p1)))
          | succ k1 =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 k1
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun p3 _ => no ((impBridge (eqBridge (rawMul (natCode (0)) (natCode (Nat.succ (Nat.succ k1)))) (rawNeg (natCode 1)) (mul_correct (natCode (0)) (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (0)) (natCode_correct (Nat.succ (Nat.succ k1)))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (0)) (natCode 1) (natCode_correct (0)) (natCode_correct 1)) (eqBridge (natCode (Nat.succ (Nat.succ k1))) (rawNeg (natCode 1)) (natCode_correct (Nat.succ (Nat.succ k1))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (0)) (rawNeg (natCode 1)) (natCode_correct (0)) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (Nat.succ (Nat.succ k1))) (natCode 1) (natCode_correct (Nat.succ (Nat.succ k1))) (natCode_correct 1))))).mp p3)))))
      | negSucc m1 =>
        cases m1 with
        | zero =>
          have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 0
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun p2 _ => no ((impBridge (eqBridge (rawMul (natCode (0)) (rawNeg (natCode (1)))) (rawNeg (natCode 1)) (mul_correct (natCode (0)) (rawNeg (natCode (1))) (natCode_correct (0)) (neg_correct (natCode (1)) (natCode_correct (1)))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (0)) (natCode 1) (natCode_correct (0)) (natCode_correct 1)) (eqBridge (rawNeg (natCode (1))) (rawNeg (natCode 1)) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (0)) (rawNeg (natCode 1)) (natCode_correct (0)) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (rawNeg (natCode (1))) (natCode 1) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct 1))))).mp p2))))
        | succ k1 =>
          have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 k1
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun p4 _ => no ((impBridge (eqBridge (rawMul (natCode (0)) (rawNeg (natCode (Nat.succ (Nat.succ k1))))) (rawNeg (natCode 1)) (mul_correct (natCode (0)) (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (natCode_correct (0)) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1))))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (0)) (natCode 1) (natCode_correct (0)) (natCode_correct 1)) (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (rawNeg (natCode 1)) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1)))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (0)) (rawNeg (natCode 1)) (natCode_correct (0)) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (natCode 1) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1)))) (natCode_correct 1))))).mp p4))))))
    | succ u0 =>
      cases u0 with
      | zero =>
        cases x1 with
        | ofNat m1 =>
          cases m1 with
          | zero =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 0
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun p5 _ => no ((impBridge (eqBridge (rawMul (natCode (1)) (natCode (0))) (rawNeg (natCode 1)) (mul_correct (natCode (1)) (natCode (0)) (natCode_correct (1)) (natCode_correct (0))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (1)) (natCode 1) (natCode_correct (1)) (natCode_correct 1)) (eqBridge (natCode (0)) (rawNeg (natCode 1)) (natCode_correct (0)) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (1)) (rawNeg (natCode 1)) (natCode_correct (1)) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (0)) (natCode 1) (natCode_correct (0)) (natCode_correct 1))))).mp p5)))))))
          | succ u1 =>
            cases u1 with
            | zero =>
              have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 0
              apply Decidable.byContradiction
              intro no
              exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun p6 _ => no ((impBridge (eqBridge (rawMul (natCode (1)) (natCode (1))) (rawNeg (natCode 1)) (mul_correct (natCode (1)) (natCode (1)) (natCode_correct (1)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (1)) (natCode 1) (natCode_correct (1)) (natCode_correct 1)) (eqBridge (natCode (1)) (rawNeg (natCode 1)) (natCode_correct (1)) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (1)) (rawNeg (natCode 1)) (natCode_correct (1)) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (1)) (natCode 1) (natCode_correct (1)) (natCode_correct 1))))).mp p6))))))))
            | succ k1 =>
              have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 k1
              apply Decidable.byContradiction
              intro no
              exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun p8 _ => no ((impBridge (eqBridge (rawMul (natCode (1)) (natCode (Nat.succ (Nat.succ k1)))) (rawNeg (natCode 1)) (mul_correct (natCode (1)) (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (1)) (natCode_correct (Nat.succ (Nat.succ k1)))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (1)) (natCode 1) (natCode_correct (1)) (natCode_correct 1)) (eqBridge (natCode (Nat.succ (Nat.succ k1))) (rawNeg (natCode 1)) (natCode_correct (Nat.succ (Nat.succ k1))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (1)) (rawNeg (natCode 1)) (natCode_correct (1)) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (Nat.succ (Nat.succ k1))) (natCode 1) (natCode_correct (Nat.succ (Nat.succ k1))) (natCode_correct 1))))).mp p8))))))))))
        | negSucc m1 =>
          cases m1 with
          | zero =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 0
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun p7 _ => no ((impBridge (eqBridge (rawMul (natCode (1)) (rawNeg (natCode (1)))) (rawNeg (natCode 1)) (mul_correct (natCode (1)) (rawNeg (natCode (1))) (natCode_correct (1)) (neg_correct (natCode (1)) (natCode_correct (1)))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (1)) (natCode 1) (natCode_correct (1)) (natCode_correct 1)) (eqBridge (rawNeg (natCode (1))) (rawNeg (natCode 1)) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (1)) (rawNeg (natCode 1)) (natCode_correct (1)) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (rawNeg (natCode (1))) (natCode 1) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct 1))))).mp p7)))))))))
          | succ k1 =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 k1
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun p9 _ => no ((impBridge (eqBridge (rawMul (natCode (1)) (rawNeg (natCode (Nat.succ (Nat.succ k1))))) (rawNeg (natCode 1)) (mul_correct (natCode (1)) (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (natCode_correct (1)) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1))))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (1)) (natCode 1) (natCode_correct (1)) (natCode_correct 1)) (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (rawNeg (natCode 1)) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1)))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (1)) (rawNeg (natCode 1)) (natCode_correct (1)) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (natCode 1) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1)))) (natCode_correct 1))))).mp p9)))))))))))
      | succ k0 =>
        cases x1 with
        | ofNat m1 =>
          cases m1 with
          | zero =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative k0 0
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => tail13 (fun _ tail14 => tail14 (fun p15 _ => no ((impBridge (eqBridge (rawMul (natCode (Nat.succ (Nat.succ k0))) (natCode (0))) (rawNeg (natCode 1)) (mul_correct (natCode (Nat.succ (Nat.succ k0))) (natCode (0)) (natCode_correct (Nat.succ (Nat.succ k0))) (natCode_correct (0))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (Nat.succ (Nat.succ k0))) (natCode 1) (natCode_correct (Nat.succ (Nat.succ k0))) (natCode_correct 1)) (eqBridge (natCode (0)) (rawNeg (natCode 1)) (natCode_correct (0)) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (Nat.succ (Nat.succ k0))) (rawNeg (natCode 1)) (natCode_correct (Nat.succ (Nat.succ k0))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (0)) (natCode 1) (natCode_correct (0)) (natCode_correct 1))))).mp p15)))))))))))))))))
          | succ u1 =>
            cases u1 with
            | zero =>
              have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative k0 0
              apply Decidable.byContradiction
              intro no
              exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => tail13 (fun _ tail14 => tail14 (fun _ tail15 => tail15 (fun p16 _ => no ((impBridge (eqBridge (rawMul (natCode (Nat.succ (Nat.succ k0))) (natCode (1))) (rawNeg (natCode 1)) (mul_correct (natCode (Nat.succ (Nat.succ k0))) (natCode (1)) (natCode_correct (Nat.succ (Nat.succ k0))) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (Nat.succ (Nat.succ k0))) (natCode 1) (natCode_correct (Nat.succ (Nat.succ k0))) (natCode_correct 1)) (eqBridge (natCode (1)) (rawNeg (natCode 1)) (natCode_correct (1)) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (Nat.succ (Nat.succ k0))) (rawNeg (natCode 1)) (natCode_correct (Nat.succ (Nat.succ k0))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (1)) (natCode 1) (natCode_correct (1)) (natCode_correct 1))))).mp p16))))))))))))))))))
            | succ k1 =>
              have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative k0 k1
              apply Decidable.byContradiction
              intro no
              exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => tail13 (fun _ tail14 => tail14 (fun _ tail15 => tail15 (fun _ tail16 => tail16 (fun _ tail17 => tail17 (fun p18 _ => no ((impBridge (eqBridge (rawMul (natCode (Nat.succ (Nat.succ k0))) (natCode (Nat.succ (Nat.succ k1)))) (rawNeg (natCode 1)) (mul_correct (natCode (Nat.succ (Nat.succ k0))) (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k1)))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (Nat.succ (Nat.succ k0))) (natCode 1) (natCode_correct (Nat.succ (Nat.succ k0))) (natCode_correct 1)) (eqBridge (natCode (Nat.succ (Nat.succ k1))) (rawNeg (natCode 1)) (natCode_correct (Nat.succ (Nat.succ k1))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (Nat.succ (Nat.succ k0))) (rawNeg (natCode 1)) (natCode_correct (Nat.succ (Nat.succ k0))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (Nat.succ (Nat.succ k1))) (natCode 1) (natCode_correct (Nat.succ (Nat.succ k1))) (natCode_correct 1))))).mp p18))))))))))))))))))))
        | negSucc m1 =>
          cases m1 with
          | zero =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative k0 0
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => tail13 (fun _ tail14 => tail14 (fun _ tail15 => tail15 (fun _ tail16 => tail16 (fun p17 _ => no ((impBridge (eqBridge (rawMul (natCode (Nat.succ (Nat.succ k0))) (rawNeg (natCode (1)))) (rawNeg (natCode 1)) (mul_correct (natCode (Nat.succ (Nat.succ k0))) (rawNeg (natCode (1))) (natCode_correct (Nat.succ (Nat.succ k0))) (neg_correct (natCode (1)) (natCode_correct (1)))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (Nat.succ (Nat.succ k0))) (natCode 1) (natCode_correct (Nat.succ (Nat.succ k0))) (natCode_correct 1)) (eqBridge (rawNeg (natCode (1))) (rawNeg (natCode 1)) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (Nat.succ (Nat.succ k0))) (rawNeg (natCode 1)) (natCode_correct (Nat.succ (Nat.succ k0))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (rawNeg (natCode (1))) (natCode 1) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct 1))))).mp p17)))))))))))))))))))
          | succ k1 =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative k0 k1
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => tail13 (fun _ tail14 => tail14 (fun _ tail15 => tail15 (fun _ tail16 => tail16 (fun _ tail17 => tail17 (fun _ tail18 => tail18 (fun p19 _ => no ((impBridge (eqBridge (rawMul (natCode (Nat.succ (Nat.succ k0))) (rawNeg (natCode (Nat.succ (Nat.succ k1))))) (rawNeg (natCode 1)) (mul_correct (natCode (Nat.succ (Nat.succ k0))) (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (natCode_correct (Nat.succ (Nat.succ k0))) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1))))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (natCode (Nat.succ (Nat.succ k0))) (natCode 1) (natCode_correct (Nat.succ (Nat.succ k0))) (natCode_correct 1)) (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (rawNeg (natCode 1)) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1)))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (natCode (Nat.succ (Nat.succ k0))) (rawNeg (natCode 1)) (natCode_correct (Nat.succ (Nat.succ k0))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (natCode 1) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1)))) (natCode_correct 1))))).mp p19)))))))))))))))))))))
  | negSucc m0 =>
    cases m0 with
    | zero =>
      cases x1 with
      | ofNat m1 =>
        cases m1 with
        | zero =>
          have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 0
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun p10 _ => no ((impBridge (eqBridge (rawMul (rawNeg (natCode (1))) (natCode (0))) (rawNeg (natCode 1)) (mul_correct (rawNeg (natCode (1))) (natCode (0)) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct (0))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (rawNeg (natCode (1))) (natCode 1) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct 1)) (eqBridge (natCode (0)) (rawNeg (natCode 1)) (natCode_correct (0)) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (rawNeg (natCode (1))) (rawNeg (natCode 1)) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (0)) (natCode 1) (natCode_correct (0)) (natCode_correct 1))))).mp p10))))))))))))
        | succ u1 =>
          cases u1 with
          | zero =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 0
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun p11 _ => no ((impBridge (eqBridge (rawMul (rawNeg (natCode (1))) (natCode (1))) (rawNeg (natCode 1)) (mul_correct (rawNeg (natCode (1))) (natCode (1)) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (rawNeg (natCode (1))) (natCode 1) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct 1)) (eqBridge (natCode (1)) (rawNeg (natCode 1)) (natCode_correct (1)) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (rawNeg (natCode (1))) (rawNeg (natCode 1)) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (1)) (natCode 1) (natCode_correct (1)) (natCode_correct 1))))).mp p11)))))))))))))
          | succ k1 =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 k1
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun p13 _ => no ((impBridge (eqBridge (rawMul (rawNeg (natCode (1))) (natCode (Nat.succ (Nat.succ k1)))) (rawNeg (natCode 1)) (mul_correct (rawNeg (natCode (1))) (natCode (Nat.succ (Nat.succ k1))) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct (Nat.succ (Nat.succ k1)))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (rawNeg (natCode (1))) (natCode 1) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct 1)) (eqBridge (natCode (Nat.succ (Nat.succ k1))) (rawNeg (natCode 1)) (natCode_correct (Nat.succ (Nat.succ k1))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (rawNeg (natCode (1))) (rawNeg (natCode 1)) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (Nat.succ (Nat.succ k1))) (natCode 1) (natCode_correct (Nat.succ (Nat.succ k1))) (natCode_correct 1))))).mp p13)))))))))))))))
      | negSucc m1 =>
        cases m1 with
        | zero =>
          have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 0
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun p12 _ => no ((impBridge (eqBridge (rawMul (rawNeg (natCode (1))) (rawNeg (natCode (1)))) (rawNeg (natCode 1)) (mul_correct (rawNeg (natCode (1))) (rawNeg (natCode (1))) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode (1)) (natCode_correct (1)))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (rawNeg (natCode (1))) (natCode 1) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct 1)) (eqBridge (rawNeg (natCode (1))) (rawNeg (natCode 1)) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (rawNeg (natCode (1))) (rawNeg (natCode 1)) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (rawNeg (natCode (1))) (natCode 1) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct 1))))).mp p12))))))))))))))
        | succ k1 =>
          have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative 0 k1
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => tail13 (fun p14 _ => no ((impBridge (eqBridge (rawMul (rawNeg (natCode (1))) (rawNeg (natCode (Nat.succ (Nat.succ k1))))) (rawNeg (natCode 1)) (mul_correct (rawNeg (natCode (1))) (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1))))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (rawNeg (natCode (1))) (natCode 1) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct 1)) (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (rawNeg (natCode 1)) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1)))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (rawNeg (natCode (1))) (rawNeg (natCode 1)) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (natCode 1) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1)))) (natCode_correct 1))))).mp p14))))))))))))))))
    | succ k0 =>
      cases x1 with
      | ofNat m1 =>
        cases m1 with
        | zero =>
          have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative k0 0
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => tail13 (fun _ tail14 => tail14 (fun _ tail15 => tail15 (fun _ tail16 => tail16 (fun _ tail17 => tail17 (fun _ tail18 => tail18 (fun _ tail19 => tail19 (fun p20 _ => no ((impBridge (eqBridge (rawMul (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (natCode (0))) (rawNeg (natCode 1)) (mul_correct (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (natCode (0)) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (natCode_correct (0))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (natCode 1) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (natCode_correct 1)) (eqBridge (natCode (0)) (rawNeg (natCode 1)) (natCode_correct (0)) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (rawNeg (natCode 1)) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (0)) (natCode 1) (natCode_correct (0)) (natCode_correct 1))))).mp p20))))))))))))))))))))))
        | succ u1 =>
          cases u1 with
          | zero =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative k0 0
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => tail13 (fun _ tail14 => tail14 (fun _ tail15 => tail15 (fun _ tail16 => tail16 (fun _ tail17 => tail17 (fun _ tail18 => tail18 (fun _ tail19 => tail19 (fun _ tail20 => tail20 (fun p21 _ => no ((impBridge (eqBridge (rawMul (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (natCode (1))) (rawNeg (natCode 1)) (mul_correct (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (natCode (1)) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (natCode 1) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (natCode_correct 1)) (eqBridge (natCode (1)) (rawNeg (natCode 1)) (natCode_correct (1)) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (rawNeg (natCode 1)) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (1)) (natCode 1) (natCode_correct (1)) (natCode_correct 1))))).mp p21)))))))))))))))))))))))
          | succ k1 =>
            have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative k0 k1
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => tail13 (fun _ tail14 => tail14 (fun _ tail15 => tail15 (fun _ tail16 => tail16 (fun _ tail17 => tail17 (fun _ tail18 => tail18 (fun _ tail19 => tail19 (fun _ tail20 => tail20 (fun _ tail21 => tail21 (fun _ tail22 => tail22 (fun p23 _ => no ((impBridge (eqBridge (rawMul (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (natCode (Nat.succ (Nat.succ k1)))) (rawNeg (natCode 1)) (mul_correct (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (natCode (Nat.succ (Nat.succ k1))) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (natCode_correct (Nat.succ (Nat.succ k1)))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (natCode 1) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (natCode_correct 1)) (eqBridge (natCode (Nat.succ (Nat.succ k1))) (rawNeg (natCode 1)) (natCode_correct (Nat.succ (Nat.succ k1))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (rawNeg (natCode 1)) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (natCode (Nat.succ (Nat.succ k1))) (natCode 1) (natCode_correct (Nat.succ (Nat.succ k1))) (natCode_correct 1))))).mp p23)))))))))))))))))))))))))
      | negSucc m1 =>
        cases m1 with
        | zero =>
          have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative k0 0
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => tail13 (fun _ tail14 => tail14 (fun _ tail15 => tail15 (fun _ tail16 => tail16 (fun _ tail17 => tail17 (fun _ tail18 => tail18 (fun _ tail19 => tail19 (fun _ tail20 => tail20 (fun _ tail21 => tail21 (fun p22 _ => no ((impBridge (eqBridge (rawMul (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (rawNeg (natCode (1)))) (rawNeg (natCode 1)) (mul_correct (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (rawNeg (natCode (1))) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (neg_correct (natCode (1)) (natCode_correct (1)))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (natCode 1) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (natCode_correct 1)) (eqBridge (rawNeg (natCode (1))) (rawNeg (natCode 1)) (neg_correct (natCode (1)) (natCode_correct (1))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (rawNeg (natCode 1)) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (rawNeg (natCode (1))) (natCode 1) (neg_correct (natCode (1)) (natCode_correct (1))) (natCode_correct 1))))).mp p22))))))))))))))))))))))))
        | succ k1 =>
          have H := Replay_signed_auto_35cc4f68954e9be1.exportedNegative k0 k1
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => tail8 (fun _ tail9 => tail9 (fun _ tail10 => tail10 (fun _ tail11 => tail11 (fun _ tail12 => tail12 (fun _ tail13 => tail13 (fun _ tail14 => tail14 (fun _ tail15 => tail15 (fun _ tail16 => tail16 (fun _ tail17 => tail17 (fun _ tail18 => tail18 (fun _ tail19 => tail19 (fun _ tail20 => tail20 (fun _ tail21 => tail21 (fun _ tail22 => tail22 (fun _ tail23 => no ((impBridge (eqBridge (rawMul (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (rawNeg (natCode (Nat.succ (Nat.succ k1))))) (rawNeg (natCode 1)) (mul_correct (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1))))) (neg_correct (natCode 1) (natCode_correct 1))) (orBridge (andBridge (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (natCode 1) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (natCode_correct 1)) (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (rawNeg (natCode 1)) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1)))) (neg_correct (natCode 1) (natCode_correct 1)))) (andBridge (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k0)))) (rawNeg (natCode 1)) (neg_correct (natCode (Nat.succ (Nat.succ k0))) (natCode_correct (Nat.succ (Nat.succ k0)))) (neg_correct (natCode 1) (natCode_correct 1))) (eqBridge (rawNeg (natCode (Nat.succ (Nat.succ k1)))) (natCode 1) (neg_correct (natCode (Nat.succ (Nat.succ k1))) (natCode_correct (Nat.succ (Nat.succ k1)))) (natCode_correct 1))))).mp tail23)))))))))))))))))))))))))
end Peanlib.SignedEncoding

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.eq_one_or_neg_one_of_mul_eq_neg_one'
  let t ← getConstInfo ``Peanlib.SignedEncoding.signed_auto_int_eq_one_or_neg_one_of_mul_eq_neg_one__prime
  unless ← isDefEq s.type t.type do throwError "Exact imported source type mismatch"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.signed_auto_int_eq_one_or_neg_one_of_mul_eq_neg_one__prime
  unless ax.isEmpty do throwError "Axioms in exact port: {ax}"
  logInfo "exact zero-axiom: Int.eq_one_or_neg_one_of_mul_eq_neg_one'"
