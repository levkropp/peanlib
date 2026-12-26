import GaussianNormMulExact
import FibAddSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.GaussianEuclidCoordinate
open Peanlib.GaussianNorm Peanlib.GaussianNormMul Peanlib.IntXgcd Peanlib.ZModInt Peanlib.SignedBits Peanlib.IntFibRecPort Peanlib.SignedEncoding Peanlib.IntFibRec Peanlib.SignedDiv
theorem zeroAdd (a:Int) : 0+a=a := (intAddCommCF 0 a).trans (Peanlib.SignedDiv.addZeroCF a)
theorem addNegSelf (a:Int) : a+(-a)=0 :=
  (congrArg (fun x:Int=>x-a) (zeroAdd a).symm).trans (signedSubSumRightCF 0 a)
theorem negAdd (a b:Int) : -(a+b)=(-a)+(-b) := by
  let A:=encode a
  let B:=encode b
  have L : decode (rawNeg (rawAdd A B))= -(a+b) :=
    (rawNeg_correct _).trans (congrArg Int.neg ((rawAdd_correct _ _).trans (congrArg₂ Int.add (decode_encode a) (decode_encode b))))
  have R : decode (rawAdd (rawNeg A) (rawNeg B))=(-a)+(-b) :=
    (rawAdd_correct _ _).trans (congrArg₂ Int.add ((rawNeg_correct _).trans (congrArg Int.neg (decode_encode a))) ((rawNeg_correct _).trans (congrArg Int.neg (decode_encode b))))
  exact L.symm.trans R
theorem mulNegRight (a b:Int) : a*(-b)=-(a*b) :=
  (intMulCommXCF a (-b)).trans ((intNegMulXCF b a).trans (congrArg Int.neg (intMulCommXCF b a)))
theorem subMul (a b c:Int) : (a-b)*c=a*c-b*c := by
  rw [Int.sub_eq_add_neg,intAddMulCF,intNegMulXCF,Int.sub_eq_add_neg]
theorem negSub (a b:Int) : -(a-b)=(-a)-(-b) := by
  rw [Int.sub_eq_add_neg,negAdd,Int.sub_eq_add_neg]
theorem subAddArrange (a b c d:Int) : (a-b)+(c-d)=(a+c)-(b+d) := by
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,negAdd,intAddAddCommClean]
theorem reFormula (x y:G) : (x*y).re=x.re*y.re-x.im*y.im := by
  change x.re*y.re+(-1:Int)*x.im*y.im=_
  rw [negOneMul,intNegMulXCF,Int.sub_eq_add_neg]
theorem imFormula (x y:G) : (x*y).im=x.re*y.im+x.im*y.re := rfl
theorem normAsSum (x:G) : x.norm=x.re*x.re+x.im*x.im := by
  change x.re*x.re-(-1:Int)*x.im*x.im=_
  rw [negOneMul,intNegMulXCF,Int.sub_eq_add_neg,Int.neg_neg]
abbrev gsub (x y:G) : G := ⟨Int.sub x.re y.re,Int.sub x.im y.im⟩
theorem reSubMul (x y z:G) : (gsub x y*z).re=(x*z).re-(y*z).re := by
  rw [reFormula,reFormula,reFormula]
  change (x.re-y.re)*z.re-(x.im-y.im)*z.im=_
  rw [subMul,subMul,Int.sub_eq_add_neg,negSub]
  exact subAddArrange _ _ _ _
theorem imSubMul (x y z:G) : (gsub x y*z).im=(x*z).im-(y*z).im := by
  rw [imFormula,imFormula,imFormula]
  change (x.re-y.re)*z.im+(x.im-y.im)*z.re=_
  rw [subMul,subMul,subAddArrange]
theorem tripleSwap (a b c:Int) : (a*b)*c=(a*c)*b :=
  (intMulAssocCF _ _ _).trans ((congrArg (a*·) (intMulCommXCF b c)).trans (intMulAssocCF _ _ _).symm)
theorem cycleMul (a b c:Int) : (a*b)*c=(b*c)*a :=
  (intMulAssocCF _ _ _).trans (intMulCommXCF a (b*c))
theorem cancelMiddle (a b c:Int) : (a+(-b))+(b+c)=a+c := by
  rw [intAddAssocClean a (-b) (b+c),←intAddAssocClean (-b) b c,intAddCommCF (-b) b,addNegSelf,zeroAdd]
theorem cancelEdges (a b c:Int) : ((-b)+a)+(c+b)=a+c := by
  rw [intAddCommCF (-b) a,intAddCommCF c b,cancelMiddle]
theorem reStarProd (a b c d:Int) :
    (a*c-b*d)*a-(a*d+b*c)*(-b)=(a*a+b*b)*c := by
  rw [subMul,mulNegRight,Int.sub_eq_add_neg,Int.neg_neg,intAddMulCF,intAddMulCF]
  have h1 : (a*c)*a=(a*a)*c := tripleSwap _ _ _
  have h2 : (b*d)*a=(a*d)*b := (cycleMul b d a).trans (congrArg (·*b) (intMulCommXCF d a))
  have h3 : (b*c)*b=(b*b)*c := tripleSwap _ _ _
  rw [h1,h2,h3,Int.sub_eq_add_neg,cancelMiddle]
theorem imStarProd (a b c d:Int) :
    (a*c-b*d)*(-b)+(a*d+b*c)*a=(a*a+b*b)*d := by
  rw [mulNegRight,subMul,negSub,Int.sub_eq_add_neg,Int.neg_neg,intAddMulCF,intAddMulCF]
  have h1 : (a*c)*b=(b*c)*a := (cycleMul a c b).trans (congrArg (·*a) (intMulCommXCF c b))
  have h2 : (b*d)*b=(b*b)*d := tripleSwap _ _ _
  have h3 : (a*d)*a=(a*a)*d := tripleSwap _ _ _
  rw [h1,h2,h3,cancelEdges,intAddCommCF ((b*b)*d) ((a*a)*d)]
theorem reConjMul (y q:G) : ((y*q)*star y).re=y.norm*q.re := by
  rw [reFormula,reFormula,imFormula,normAsSum]
  change (y.re*q.re-y.im*q.im)*y.re-(y.re*q.im+y.im*q.re)*(-y.im)=_
  exact reStarProd _ _ _ _
theorem imConjMul (y q:G) : ((y*q)*star y).im=y.norm*q.im := by
  rw [imFormula,reFormula,imFormula,normAsSum]
  change (y.re*q.re-y.im*q.im)*(-y.im)+(y.re*q.im+y.im*q.re)*y.re=_
  exact imStarProd _ _ _ _
theorem reRemainderProduct (x y q:G) :
    (gsub x (y*q)*star y).re=(x*star y).re-y.norm*q.re := by
  rw [reSubMul,reConjMul]
theorem imRemainderProduct (x y q:G) :
    (gsub x (y*q)*star y).im=(x*star y).im-y.norm*q.im := by
  rw [imSubMul,imConjMul]
end Peanlib.GaussianEuclidCoordinate
#print axioms Peanlib.GaussianEuclidCoordinate.reSubMul
#print axioms Peanlib.GaussianEuclidCoordinate.imSubMul
#print axioms Peanlib.GaussianEuclidCoordinate.reConjMul
#print axioms Peanlib.GaussianEuclidCoordinate.imConjMul
#print axioms Peanlib.GaussianEuclidCoordinate.reRemainderProduct
#print axioms Peanlib.GaussianEuclidCoordinate.imRemainderProduct
