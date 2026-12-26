import PellGeneralSupport
import PellProductArithmetic
import QuadPort_x_mul
namespace Peanlib.PellGeneralProductExact
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.PellGeneralSupport
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem positiveDecoded (c : Code) (h : c.neg<c.pos) : 0<decode c := by
  have hn : (natCode 0).pos+c.neg < (natCode 0).neg+c.pos := by
    change 0+c.neg < 0+c.pos
    rw [Nat.zero_add,Nat.zero_add]
    exact h
  have h' := (rawLtIff (natCode 0) c).mp hn
  rw [natCode_correct] at h'
  exact h'
theorem xMulPos {d : Int} {a b : Sol d} (ha : 0<sx a) (hb : 0<sx b) : 0<px a b := by
  let D := encode d
  let X := encode (sx a)
  let Y := encode (sy a)
  let U := encode (sx b)
  let V := encode (sy b)
  let C := rawAdd (rawMul X U) (rawMul D (rawMul Y V))
  have h : C.neg<C.pos := PellProductReplay.arithmetic.2.1 D.pos D.neg X.pos X.neg Y.pos Y.neg U.pos U.neg V.pos V.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _)
    (norm a) (norm b) ((posCode _).mp ha) ((posCode _).mp hb)
  have dc : decode C = sx a*sx b + d*(sy a*sy b) :=
    add_correct _ _ (mul_correct _ _ (decode_encode _) (decode_encode _))
      (mul_correct _ _ (decode_encode _) (mul_correct _ _ (decode_encode _) (decode_encode _)))
  have e : decode C = px a b :=
    dc.trans (Peanlib.CheckedQuadPort.x_mul a b).symm
  exact e ▸ positiveDecoded C h
theorem yMulPos {d : Int} {a b : Sol d} (hax : 0<sx a) (hay : 0<sy a) (hbx : 0<sx b) (hby : 0<sy b) : 0<py a b := by
  let X := encode (sx a)
  let Y := encode (sy a)
  let U := encode (sx b)
  let V := encode (sy b)
  let C := rawAdd (rawMul X V) (rawMul Y U)
  have h : C.neg<C.pos := PellProductReplay.arithmetic.2.2 X.pos X.neg Y.pos Y.neg U.pos U.neg V.pos V.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _)
    ((posCode _).mp hax) ((posCode _).mp hay) ((posCode _).mp hbx) ((posCode _).mp hby)
  have e : decode C = py a b :=
    add_correct _ _ (mul_correct _ _ (decode_encode _) (decode_encode _))
      (mul_correct _ _ (decode_encode _) (decode_encode _))
  exact e ▸ positiveDecoded C h
theorem exactXMul : ∀ {d : Int} {a b : Sol d}, Int.lt 0 (sx a) → Int.lt 0 (sx b) → Int.lt 0 (px a b) := xMulPos
theorem exactYMul : ∀ {d : Int} {a b : Sol d}, Int.lt 0 (sx a) → Int.lt 0 (sy a) → Int.lt 0 (sx b) → Int.lt 0 (sy b) → Int.lt 0 (py a b) := yMulPos
end Peanlib.PellGeneralProductExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`Pell.Solution₁.x_mul_pos,`Peanlib.PellGeneralProductExact.exactXMul),(`Pell.Solution₁.y_mul_pos,`Peanlib.PellGeneralProductExact.exactYMul)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms {proof}"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellGeneralProductExact.exactXMul
#print axioms Peanlib.PellGeneralProductExact.exactYMul
