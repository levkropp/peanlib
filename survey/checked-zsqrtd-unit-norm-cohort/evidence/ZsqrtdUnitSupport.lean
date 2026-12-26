import GaussianUnitSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdUnitSupport
open Peanlib.GaussianUnitSupport Peanlib.GaussianEuclidCoordinate Peanlib.IntFibRecPort Peanlib.IntXgcd Peanlib.ZModInt Peanlib.SignedDiv Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.Compare
theorem ext {d:Int} {x y:Zsqrtd d} (hr:x.re=y.re) (hi:x.im=y.im) : x=y := by
  cases x
  cases y
  exact congrArg₂ Zsqrtd.mk hr hi
theorem reFormula {d:Int} (x y:Zsqrtd d) : (x*y).re=x.re*y.re+d*x.im*y.im := rfl
theorem imFormula {d:Int} (x y:Zsqrtd d) : (x*y).im=x.re*y.im+x.im*y.re := rfl
theorem fourReorder (a b c d:Int) : (a+d)+(b+c)=(a+b)+(c+d) :=
  (intAddAddCommClean a d b c).trans (congrArg ((a+b)+·) (intAddCommCF d c))
theorem fourMulSwap (d a b c:Int) : (d*(a*b))*c=a*((d*b)*c) := by
  calc
    _ = ((d*a)*b)*c := congrArg (·*c) (intMulAssocCF d a b).symm
    _ = ((a*d)*b)*c := congrArg (fun x:Int=>(x*b)*c) (intMulCommXCF d a)
    _ = (a*(d*b))*c := congrArg (·*c) (intMulAssocCF a d b)
    _ = _ := intMulAssocCF a (d*b) c
theorem assocRe (d a b c e f g:Int) :
    (a*c+d*b*e)*f+d*(a*e+b*c)*g = a*(c*f+d*e*g)+d*b*(c*g+e*f) := by
  rw [intAddMulCF (a*c) (d*b*e) f,intMulAddClean d (a*e) (b*c),intAddMulCF (d*(a*e)) (d*(b*c)) g,
    intMulAddClean a (c*f) (d*e*g),intMulAddClean (d*b) (c*g) (e*f)]
  rw [intMulAssocCF a c f,intMulAssocCF (d*b) e f,fourMulSwap d a e g,←intMulAssocCF d b c,intMulAssocCF (d*b) c g]
  exact fourReorder _ _ _ _
theorem assocIm (d a b c e f g:Int) :
    (a*c+d*b*e)*g+(a*e+b*c)*f = a*(c*g+e*f)+b*(c*f+d*e*g) := by
  rw [intAddMulCF,intAddMulCF,intMulAddClean,intMulAddClean]
  have h1:(d*b*e)*g=b*(d*e*g) := by
    rw [intMulCommXCF d b,intMulAssocCF b d e,intMulAssocCF b (d*e) g]
  rw [intMulAssocCF a c g,h1,intMulAssocCF a e f,intMulAssocCF b c f]
  exact fourReorder _ _ _ _
theorem qMulAssoc {d:Int} (x y z:Zsqrtd d) : (x*y)*z=x*(y*z) := by
  apply ext
  · exact assocRe d x.re x.im y.re y.im z.re z.im
  · exact assocIm d x.re x.im y.re y.im z.re z.im
theorem qOneMul {d:Int} (x:Zsqrtd d) : (1:Zsqrtd d)*x=x := by
  apply ext
  · change (1:Int)*x.re+d*0*x.im=x.re
    rw [intMulCommXCF 1 x.re,intMulOneCF,Int.mul_zero,intZeroMul]
    exact Peanlib.SignedDiv.addZeroCF _
  · change (1:Int)*x.im+0*x.re=x.im
    rw [intMulCommXCF 1 x.im,intMulOneCF,intZeroMul]
    exact Peanlib.SignedDiv.addZeroCF _
theorem qMulOne {d:Int} (x:Zsqrtd d) : x*1=x := by
  apply ext
  · change x.re*1+d*x.im*0=x.re
    rw [intMulOneCF,Int.mul_zero]
    exact Peanlib.SignedDiv.addZeroCF _
  · change x.re*0+x.im*1=x.im
    rw [Int.mul_zero,intMulOneCF]
    exact Peanlib.GaussianEuclidCoordinate.zeroAdd _
theorem qMulComm {d:Int} (x y:Zsqrtd d) : x*y=y*x := by
  apply ext
  · change x.re*y.re+d*x.im*y.im=y.re*x.re+d*y.im*x.im
    rw [intMulCommXCF x.re y.re,tripleSwap d x.im y.im]
  · change x.re*y.im+x.im*y.re=y.re*x.im+y.im*x.re
    rw [intMulCommXCF x.re y.im,intMulCommXCF x.im y.re,intAddCommCF]
@[instance_reducible] def qMonoid (d:Int) : Monoid (Zsqrtd d) where
  mul := fun a b=>a*b
  one := 1
  mul_assoc := qMulAssoc
  one_mul := qOneMul
  mul_one := qMulOne
  npow := @npowRec (Zsqrtd d) ⟨1⟩ ⟨(·*·)⟩
  npow_zero := fun _=>rfl
  npow_succ := fun _ _=>rfl
@[instance_reducible] def rawMonoid (d:Int) : Monoid (Zsqrtd d) := (@Zsqrtd.commRing d).toMonoid
abbrev qUnit {d:Int} (x:Zsqrtd d) := @IsUnit (Zsqrtd d) (qMonoid d) x
abbrev qRe {d:Int} (x:Zsqrtd d) := encode x.re
abbrev qIm {d:Int} (x:Zsqrtd d) := encode x.im
abbrev qNr {d:Int} (x:Zsqrtd d) := encode x.norm
abbrev qReRaw (d:Code) (a b c e:Code) := rawAdd (rawMul a c) (rawMul (rawMul d b) e)
abbrev qImRaw (a b c e:Code) := rawAdd (rawMul a e) (rawMul b c)
abbrev qNormRaw (d a b:Code) := rawAdd (rawMul a a) (rawNeg (rawMul (rawMul d b) b))
theorem reMulGraph {d:Int} (x y:Zsqrtd d) : Eqv (qReRaw (encode d) (qRe x) (qIm x) (qRe y) (qIm y)) (qRe (x*y)) := by
  apply (eqv_iff _ _).mpr
  exact (rawAdd_correct _ _).trans ((congrArg₂ Int.add (Peanlib.GaussianNormMul.rawMulEncode _ _)
    ((rawMul_correct _ _).trans (congrArg₂ Int.mul (Peanlib.GaussianNormMul.rawMulEncode _ _) (decode_encode _)))).trans (decode_encode _).symm)
theorem imMulGraph {d:Int} (x y:Zsqrtd d) : Eqv (qImRaw (qRe x) (qIm x) (qRe y) (qIm y)) (qIm (x*y)) := by
  apply (eqv_iff _ _).mpr
  exact (rawAdd_correct _ _).trans ((congrArg₂ Int.add (Peanlib.GaussianNormMul.rawMulEncode _ _) (Peanlib.GaussianNormMul.rawMulEncode _ _)).trans (decode_encode _).symm)
theorem normGraph {d:Int} (x:Zsqrtd d) : Eqv (qNormRaw (encode d) (qRe x) (qIm x)) (qNr x) := by
  apply (eqv_iff _ _).mpr
  exact (rawAdd_correct _ _).trans ((congrArg₂ Int.add (Peanlib.GaussianNormMul.rawMulEncode _ _)
    ((rawNeg_correct _).trans (congrArg Int.neg ((rawMul_correct _ _).trans (congrArg₂ Int.mul (Peanlib.GaussianNormMul.rawMulEncode _ _) (decode_encode _)))))).trans (decode_encode _).symm)
theorem decodeProd1 {d:Int} {x y:Zsqrtd d}
    (hr:Eqv (qReRaw (encode d) (qRe x) (qIm x) (qRe y) (qIm y)) ⟨1,0⟩)
    (hi:Eqv (qImRaw (qRe x) (qIm x) (qRe y) (qIm y)) ⟨0,0⟩) : x*y=1 := by
  apply ext
  · exact (decode_encode _).symm.trans (((eqv_iff _ _).mp (reMulGraph x y)).symm.trans (((eqv_iff _ _).mp hr).trans (Peanis.Analysis.Difference.pos 1)))
  · exact (decode_encode _).symm.trans (((eqv_iff _ _).mp (imMulGraph x y)).symm.trans (((eqv_iff _ _).mp hi).trans (Peanis.Analysis.Difference.pos 0)))
theorem encNeg (x:Int) : encode (-x)=rawNeg (encode x) := by
  cases x with
  | ofNat n=>cases n <;> rfl
  | negSucc n=>rfl
theorem normAbsCode {d:Int} (x:Zsqrtd d) : x.norm.natAbs=(qNr x).pos+(qNr x).neg :=
  (congrArg Int.natAbs (decode_encode x.norm)).symm.trans (natAbs_correct _ (encode_normal _))
end Peanlib.ZsqrtdUnitSupport
#print axioms Peanlib.ZsqrtdUnitSupport.qMulAssoc
#print axioms Peanlib.ZsqrtdUnitSupport.qMonoid
#print axioms Peanlib.ZsqrtdUnitSupport.qMulComm
#print axioms Peanlib.ZsqrtdUnitSupport.reMulGraph
#print axioms Peanlib.ZsqrtdUnitSupport.normGraph
#print axioms Peanlib.ZsqrtdUnitSupport.decodeProd1
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.ZsqrtdUnitSupport.rawMonoid) (mkConst `Peanlib.ZsqrtdUnitSupport.qMonoid) | throwError "raw general quadratic monoid not defeq"
  logInfo "whole arbitrary d raw quadratic monoid kernel defeq"
