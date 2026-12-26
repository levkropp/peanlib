import GaussianNormExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.GaussianNormMul
open Peanlib.GaussianNorm Peanlib.SignedEncoding Peanlib.Compare Peanlib.IntXgcd Peanlib.ZModInt
abbrev reC (x:G) := encode x.re
abbrev imC (x:G) := encode x.im
abbrev reRaw (x y:G) := rawAdd (rawMul (reC x) (reC y)) (rawNeg (rawMul (imC x) (imC y)))
abbrev imRaw (x y:G) := rawAdd (rawMul (reC x) (imC y)) (rawMul (imC x) (reC y))
theorem rawMulEncode (a b:Int) : decode (rawMul (encode a) (encode b))=a*b :=
  (rawMul_correct _ _).trans (congrArg₂ (·*·) (decode_encode a) (decode_encode b))
theorem reMulGraph (x y:G) : Eqv (reRaw x y) (encode (x*y).re) := by
  apply (eqv_iff _ _).mpr
  have h : decode (reRaw x y) = x.re*y.re + -(x.im*y.im) :=
    (rawAdd_correct _ _).trans (congrArg₂ (·+·) (rawMulEncode _ _) ((rawNeg_correct _).trans (congrArg Int.neg (rawMulEncode _ _))))
  have e : (x*y).re=x.re*y.re+ -(x.im*y.im) := by
    change x.re*y.re+(-1:Int)*x.im*y.im=_
    rw [negOneMul,intNegMulXCF]
  exact h.trans (e.symm.trans (decode_encode _).symm)
theorem imMulGraph (x y:G) : Eqv (imRaw x y) (encode (x*y).im) := by
  apply (eqv_iff _ _).mpr
  exact (rawAdd_correct _ _).trans ((congrArg₂ (·+·) (rawMulEncode _ _) (rawMulEncode _ _)).trans (decode_encode _).symm)
abbrev absCode (x:Code) := x.pos+x.neg
abbrev normCode (x:G) := absCode (reC x)*absCode (reC x)+absCode (imC x)*absCode (imC x)
theorem absCodeEq (x:Int) : absCode (encode x)=x.natAbs :=
  (natAbs_correct (encode x) (encode_normal _)).symm.trans (congrArg Int.natAbs (decode_encode x))
theorem normCodeEq (x:G) : normCode x=x.norm.natAbs := by
  unfold normCode
  rw [show absCode (reC x)=nr x from absCodeEq _,show absCode (imC x)=ni x from absCodeEq _]
  exact (normMagnitude x).symm
theorem normCodePositive (x:G) (h:x≠0) : 0<normCode x := by
  have hp : 0<pp x := (graphPos x).mpr (fun hzero=>h ((zeroMagnitude x).mp hzero))
  have E : pp x=normCode x := (graphMag x).trans (by
    unfold normCode
    rw [show absCode (reC x)=nr x from absCodeEq _,show absCode (imC x)=ni x from absCodeEq _])
  exact E ▸ hp
end Peanlib.GaussianNormMul
#print axioms Peanlib.GaussianNormMul.reMulGraph
#print axioms Peanlib.GaussianNormMul.imMulGraph
#print axioms Peanlib.GaussianNormMul.normCodeEq
#print axioms Peanlib.GaussianNormMul.normCodePositive
