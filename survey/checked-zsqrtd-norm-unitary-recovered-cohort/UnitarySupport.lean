import Replay
import ZsqrtdMulSupport
namespace Peanlib.QuadNormUnitaryRecovered
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.ZsqrtdMulSupport
set_option maxHeartbeats 0
local instance intEqStable (a b:Int):Stable (a=b) := ⟨Decidable.byContradiction⟩
local instance quadEqStable {d:Int}(a b:Zsqrtd d):Stable (a=b) := ⟨fun h=>ext
 (Stable.take (fun no=>h (fun e=>no (congrArg Zsqrtd.re e))))
 (Stable.take (fun no=>h (fun e=>no (congrArg Zsqrtd.im e))))⟩
abbrev qN (d a b:Code):Code := rawAdd (rawMul a a) (rawNeg (rawMul (rawMul d b) b))
abbrev qNR {d:Int}(x:Zsqrtd d):Int := x.re*x.re-d*x.im*x.im
def qOne {d:Int}:Zsqrtd d := ⟨1,0⟩
def qStar {d:Int}(x:Zsqrtd d):Zsqrtd d := ⟨x.re,-x.im⟩
def qMul {d:Int}(x y:Zsqrtd d):Zsqrtd d := ⟨x.re*y.re+d*x.im*y.im,x.re*y.im+x.im*y.re⟩
abbrev qUnitary {d:Int}(x:Zsqrtd d):Prop := qMul (qStar x) x=qOne ∧ qMul x (qStar x)=qOne
abbrev PairOne (d a b c e:Code):Prop := nPair (Eqv (qReRaw d a b c e) (pc 1)) (Eqv (qImRaw a b c e) (pc 0))
abbrev BothOne (d a b:Code):Prop := nPair (PairOne d a b a (rawNeg b)) (PairOne d a (rawNeg b) a b)
abbrev Formula := ∀ dp dn ap an bp bn np nn:Nat,
 Normal ⟨dp,dn⟩→Normal ⟨ap,an⟩→Normal ⟨bp,bn⟩→Normal ⟨np,nn⟩→
 Eqv (qN ⟨dp,dn⟩ ⟨ap,an⟩ ⟨bp,bn⟩) ⟨np,nn⟩→
 nPair (Eqv ⟨np,nn⟩ (pc 1)→BothOne ⟨dp,dn⟩ ⟨ap,an⟩ ⟨bp,bn⟩)
 (BothOne ⟨dp,dn⟩ ⟨ap,an⟩ ⟨bp,bn⟩→Eqv ⟨np,nn⟩ (pc 1))
theorem checked : Formula := Replay.exportedNegative
theorem normGraph {d:Int}(x:Zsqrtd d):Eqv (qN (encode d) (encode x.re) (encode x.im)) (encode (qNR x)):= by
 apply (eqv_iff _ _).mpr
 simp only [rawAdd_correct,rawMul_correct,rawNeg_correct,decode_encode]
 exact Int.sub_eq_add_neg.symm
theorem encNeg (x:Int):encode (-x)=rawNeg (encode x):= by
 cases x with
 | ofNat n=>cases n <;> rfl
 | negSucc n=>rfl
theorem decodePC (n:Nat):decode (pc n)=Int.ofNat n := Peanis.Analysis.Difference.pos n
theorem pairOneIff {d:Int}(x y:Zsqrtd d):PairOne (encode d) (encode x.re) (encode x.im) (encode y.re) (encode y.im) ↔ qMul x y=qOne := by
 have reG : Eqv (qReRaw (encode d) (encode x.re) (encode x.im) (encode y.re) (encode y.im)) (pc 1) ↔ (qMul x y).re=Int.ofNat 1 := by
  refine (eqv_iff _ _).trans ?_
  simp only [qReRaw,rawAdd_correct,rawMul_correct,decode_encode,decodePC]
  rfl
 have imG : Eqv (qImRaw (encode x.re) (encode x.im) (encode y.re) (encode y.im)) (pc 0) ↔ (qMul x y).im=Int.ofNat 0 := by
  refine (eqv_iff _ _).trans ?_
  simp only [qImRaw,rawAdd_correct,rawMul_correct,decode_encode,decodePC]
  rfl
 exact (nAndIff reG imG).trans ⟨fun h=>ext h.1 h.2,fun h=>⟨congrArg Zsqrtd.re h,congrArg Zsqrtd.im h⟩⟩
theorem bothIff {d:Int}(x:Zsqrtd d):BothOne (encode d) (encode x.re) (encode x.im)↔qUnitary x := by
 have a:=pairOneIff x (qStar x);have b:=pairOneIff (qStar x) x
 change PairOne (encode d) (encode x.re) (encode x.im) (encode x.re) (encode (-x.im)) ↔ _ at a
 change PairOne (encode d) (encode x.re) (encode (-x.im)) (encode x.re) (encode x.im) ↔ _ at b
 rw [encNeg] at a b
 exact (nAndIff a b).trans ⟨fun h=>⟨h.2,h.1⟩,fun h=>⟨h.2,h.1⟩⟩
theorem oneIff (x:Int):Eqv (encode x) (pc 1)↔x=1 := by
 refine (eqv_iff _ _).trans ?_
 rw [decode_encode,decodePC]
 rfl
theorem exactUnitary {d:Int}(x:Zsqrtd d):qNR x=1↔qUnitary x := by
 let D:=encode d;let A:=encode x.re;let B:=encode x.im;let N:=encode (qNR x)
 have h:=checked D.pos D.neg A.pos A.neg B.pos B.neg N.pos N.neg (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (normGraph x)
 exact (nBiIff (oneIff (qNR x)) (bothIff x)).mp h
end Peanlib.QuadNormUnitaryRecovered
#print axioms Peanlib.QuadNormUnitaryRecovered.checked
#print axioms Peanlib.QuadNormUnitaryRecovered.exactUnitary

#print axioms Peanlib.QuadNormUnitaryRecovered.normGraph
#print axioms Peanlib.QuadNormUnitaryRecovered.encNeg
#print axioms Peanlib.QuadNormUnitaryRecovered.pairOneIff
#print axioms Peanlib.QuadNormUnitaryRecovered.bothIff
#print axioms Peanlib.QuadNormUnitaryRecovered.oneIff
