import Replay
import SumTwoSquaresRootView
import IntSemantic
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.SumTwoSquaresSignedCoprime
open Peanlib.Compare Peanlib.QuadraticHost Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.SumTwoSquaresRootView Peanlib.SignedEncoding
def icoprime (x y:Int) := ∃ u v : Int, Int.add (Int.mul u x) (Int.mul v y)=Int.ofNat 1
theorem oneMulInt (x:Int) : Int.mul (Int.ofNat 1) x=x := by
  cases x with
  | ofNat x => exact congrArg Int.ofNat (Nat.one_mul x)
  | negSucc x =>
    change Int.negOfNat (1*(x+1))=Int.negSucc x
    rw [Nat.one_mul]
    rfl
theorem sqAbs (x:Int) : Int.pow x 2=Int.ofNat (x.natAbs*x.natAbs) := by
  cases x with
  | ofNat x => exact congrArg Int.ofNat (congrArg (fun m:Nat=>m*x) (Nat.one_mul x))
  | negSucc x => exact congrArg Int.ofNat (congrArg (fun m:Nat=>m*(x+1)) (Nat.one_mul (x+1)))
theorem absCoord (x:Int) : (encode x).pos+(encode x).neg=x.natAbs :=
  ((congrArg Int.natAbs (decode_encode x)).symm.trans (natAbs_correct (encode x) (encode_normal x))).symm
theorem exact_signed {n x y : Int} (h : n=Int.pow x 2+Int.pow y 2) (hc : icoprime x y) :
    cleanSquare n.natAbs (zneg n.natAbs (zone n.natAbs)) := by
  obtain ⟨u,v,hu⟩:=hc
  let X:=encode x;let Y:=encode y;let U:=encode u;let V:=encode v
  have sumMag : n.natAbs=x.natAbs*x.natAbs+y.natAbs*y.natAbs := by
    exact congrArg Int.natAbs (h.trans ((congrArg (fun a:Int=>a+Int.pow y 2) (sqAbs x)).trans (congrArg (fun a:Int=>Int.ofNat (x.natAbs*x.natAbs)+a) (sqAbs y))))
  have sumCode : n.natAbs=(X.pos+X.neg)*(X.pos+X.neg)+(Y.pos+Y.neg)*(Y.pos+Y.neg) := by
    rw [absCoord x,absCoord y]
    exact sumMag
  have prodCode := add_correct (rawMul U X) (rawMul V Y) (mul_correct U X (decode_encode u) (decode_encode x)) (mul_correct V Y (decode_encode v) (decode_encode y))
  have e : Eqv (rawAdd (rawMul U X) (rawMul V Y)) (natCode 1) :=
    (eqv_iff _ _).mpr (prodCode.trans (hu.trans (natCode_correct 1).symm))
  change ((U.pos*X.pos+U.neg*X.neg)+(V.pos*Y.pos+V.neg*Y.neg))+0 = ((U.neg*X.pos+U.pos*X.neg)+(V.neg*Y.pos+V.pos*Y.neg))+1 at e
  rw [Nat.add_zero] at e
  apply rootFrom
  exact Replay.exportedNegative n.natAbs X.pos X.neg Y.pos Y.neg U.pos U.neg V.pos V.neg sumCode (encode_normal x) (encode_normal y) e
end Peanlib.SumTwoSquaresSignedCoprime
#print axioms Peanlib.SumTwoSquaresSignedCoprime.icoprime
#print axioms Peanlib.SumTwoSquaresSignedCoprime.sqAbs
#print axioms Peanlib.SumTwoSquaresSignedCoprime.exact_signed
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_isCoprime
  let t ← getConstInfo ``Peanlib.SumTwoSquaresSignedCoprime.exact_signed
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {s.type} vs {t.type}"
  let ax ← collectAxioms ``Peanlib.SumTwoSquaresSignedCoprime.exact_signed
  unless ax.isEmpty do throwError "Axioms {ax}"
  logInfo "exact zero-axiom: ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_isCoprime"
