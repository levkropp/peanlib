import GRRatSignedFractionSupport
import GRNNRatAdditionSupport
namespace GaussianRat.GRRatSignedFractionAddSupport
open GaussianRat.RatCoreBridge GaussianRat.RatProductBridge GaussianRat.RatSignedNormalizeBridge
open GaussianRat.RatDivisionBridge GaussianRat.RatAdditionBridge GaussianRat.GRRatSignedFractionSupport GaussianRat.SignedEncoding

abbrev DistribCert := ∀ ap an bp bn cp cn : Nat,
  ((ap+bp)*cp+(an+bn)*cn)+((an*cp+ap*cn)+(bn*cp+bp*cn)) =
  ((an+bn)*cp+(ap+bp)*cn)+((ap*cp+an*cn)+(bp*cp+bn*cn))

theorem intAddMul (cert : DistribCert) (a b c : Int) :
    Int.mul (Int.add a b) c=Int.add (Int.mul a c) (Int.mul b c) := by
  let A := encode a
  let B := encode b
  let C := encode c
  have h := cert A.pos A.neg B.pos B.neg C.pos C.neg
  change Eqv (rawMul (rawAdd A B) C) (rawAdd (rawMul A C) (rawMul B C)) at h
  have hl := mul_correct (rawAdd A B) C (add_correct A B (decode_encode a) (decode_encode b)) (decode_encode c)
  have hr := add_correct (rawMul A C) (rawMul B C) (mul_correct A C (decode_encode a) (decode_encode c)) (mul_correct B C (decode_encode b) (decode_encode c))
  exact hl.symm.trans (((eqv_iff _ _).mp h).trans hr)

theorem addRawSame (ac : AddCert) (cert : CrossEqCert) (dc : DistribCert) (a b d : Int) :
    radd ac (divSigned a d) (divSigned b d)=divSigned (Int.add a b) d := by
  by_cases hd : d=0
  · rw [hd,GaussianRat.RatSignedNormalizeBridge.divZero,GaussianRat.RatSignedNormalizeBridge.divZero,GaussianRat.RatSignedNormalizeBridge.divZero]
    exact addFullNorm ac rzero rzero
  · let x := divSigned a d
    let y := divSigned b d
    obtain ⟨g,ga,gd⟩ := divScale a d hd
    obtain ⟨h,hb,hd'⟩ := divScale b d hd
    have term1 : Int.mul (Int.mul x.num (Int.ofNat y.den)) d=Int.mul a (Int.ofNat (rawDen x y)) := by
      calc
        _ = Int.mul (Int.mul x.num (Int.ofNat y.den)) (Int.mul g (Int.ofNat x.den)) := congrArg (Int.mul (Int.mul x.num (Int.ofNat y.den))) gd
        _ = Int.mul (Int.mul x.num g) (Int.mul (Int.ofNat y.den) (Int.ofNat x.den)) := intMulInterchange _ _ _ _
        _ = Int.mul (Int.mul g x.num) (Int.mul (Int.ofNat x.den) (Int.ofNat y.den)) := congrArg₂ Int.mul (intMulComm _ _) (intMulComm _ _)
        _ = Int.mul a (Int.ofNat (rawDen x y)) := congrArg (fun z : Int => Int.mul z (Int.ofNat (rawDen x y))) ga.symm
    have term2 : Int.mul (Int.mul y.num (Int.ofNat x.den)) d=Int.mul b (Int.ofNat (rawDen x y)) := by
      calc
        _ = Int.mul (Int.mul y.num (Int.ofNat x.den)) (Int.mul h (Int.ofNat y.den)) := congrArg (Int.mul (Int.mul y.num (Int.ofNat x.den))) hd'
        _ = Int.mul (Int.mul y.num h) (Int.mul (Int.ofNat x.den) (Int.ofNat y.den)) := intMulInterchange _ _ _ _
        _ = Int.mul (Int.mul h y.num) (Int.mul (Int.ofNat x.den) (Int.ofNat y.den)) := congrArg (fun z : Int => Int.mul z (Int.ofNat (rawDen x y))) (intMulComm _ _)
        _ = Int.mul b (Int.ofNat (rawDen x y)) := congrArg (fun z : Int => Int.mul z (Int.ofNat (rawDen x y))) hb.symm
    have e : Int.mul (rawNum x y) d=Int.mul (Int.add a b) (Int.ofNat (rawDen x y)) := by
      exact (intAddMul dc _ _ d).trans ((congrArg₂ Int.add term1 term2).trans (intAddMul dc a b (Int.ofNat (rawDen x y))).symm)
    exact (addFullNorm ac x y).trans (divEqCross cert (ofNatNe (productDenNe x y)) hd e)
end GaussianRat.GRRatSignedFractionAddSupport
#print axioms GaussianRat.GRRatSignedFractionAddSupport.intAddMul
#print axioms GaussianRat.GRRatSignedFractionAddSupport.addRawSame
