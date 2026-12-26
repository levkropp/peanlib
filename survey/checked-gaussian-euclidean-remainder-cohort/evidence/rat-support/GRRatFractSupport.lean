import GRRatFloorSupport
import GRNNRatSignedAbsSupport
namespace GaussianRat.GRRatFractSupport
open GaussianRat.RatCoreBridge GaussianRat.RatOrderBridge GaussianRat.RatSignedNormalizeBridge GaussianRat.RatProductBridge GaussianRat.RatDivisionBridge
open GaussianRat.RatAdditionBridge GaussianRat.GRRatFloorSupport GaussianRat.GRNNRatCeilSupport GaussianRat.GRNNRatSignedAbsSupport
open GaussianRat.Analysis.Difference

abbrev FractCert := ∀ ap an tp tn rp rn d : Nat,
  rp+(an+tp)=rn+(ap+tn) → ap+tn<an+(tp+d) → rp+0<rn+d

def rfract (ac : AddCert) (q : Rat) : Rat := rsub ac q (rint (Rat.floor q))

theorem fractDen (ac : AddCert) (q : Rat) : (rfract ac q).den=q.den :=
  subIntDen ac q (Rat.floor q)

theorem fractNum (ac : AddCert) (a : Rat) :
    (rfract ac a).num=Int.add a.num (Int.neg (Int.mul (Rat.floor a) (Int.ofNat a.den))) := by
  let b := rint (Rat.floor a)
  let z := rfract ac a
  have h := subCross ac a b
  have hden := fractDen ac a
  change Int.mul (Int.mul z.num (Int.ofNat a.den)) 1=Int.mul (rawSubNum a b) (Int.ofNat z.den) at h
  have e : Int.mul z.num (Int.ofNat a.den)=Int.mul (rawSubNum a b) (Int.ofNat a.den) :=
    (intMulOne _).symm.trans (h.trans (congrArg (Int.mul (rawSubNum a b)) (congrArg Int.ofNat hden)))
  have v := intCancelPos z.num (rawSubNum a b) a.den (denPos a) e
  change z.num=Int.add (Int.mul a.num 1) (Int.neg (Int.mul b.num (Int.ofNat a.den))) at v
  exact v.trans (congrArg (fun t : Int => Int.add t (Int.neg (Int.mul b.num (Int.ofNat a.den)))) (intMulOne a.num))

theorem fractNumLtDen (ac : AddCert) (fc : FloorCert) (bc : BoundCert) (sc : FractCert) (a : Rat) :
    Int.lt (rfract ac a).num (Int.ofNat a.den) := by
  let t := Int.mul (Rat.floor a) (Int.ofNat a.den)
  let z := (rfract ac a).num
  have e := fractNum ac a
  have nc := negCoords t
  have en : value (ineg t) (ipos t)=Int.neg t :=
    (congrArg₂ value nc.1.symm nc.2.symm).trans (decode (Int.neg t))
  have sum : value (ipos a.num+ineg t) (ineg a.num+ipos t)=Int.add a.num (Int.neg t) :=
    (add _ _ _ _).trans (congrArg₂ Int.add (decode a.num) en)
  have eq0 := (GaussianRat.Analysis.Difference.eq _ _ _ _).mp ((decode z).trans (e.trans sum.symm))
  have eq1 : ipos z+(ineg a.num+ipos t)=ineg z+(ipos a.num+ineg t) := eq0
  have upper := floorUpper fc bc a
  have ht : Int.mul (Int.add (Rat.floor a) 1) (Int.ofNat a.den)=Int.add t (Int.ofNat a.den) :=
    (intAddScale _ _ _).trans (congrArg₂ Int.add rfl (show Int.mul 1 (Int.ofNat a.den)=Int.ofNat a.den from Int.one_mul _))
  have ut := Eq.mp (congrArg (fun z : Int => Int.lt a.num z) ht) upper
  have de : value (ipos t+a.den) (ineg t+0)=Int.add t (Int.ofNat a.den) :=
    (add _ _ _ _).trans (congrArg₂ Int.add (decode t) (pos a.den))
  have lt0 := (rawLt _ _ _ _).mp (Eq.mpr (congrArg₂ Int.lt (decode a.num) de) ut)
  have lt1 : ipos a.num+ineg t<ineg a.num+(ipos t+a.den) := lt0
  exact (signedLt z (Int.ofNat a.den)).mpr (sc _ _ _ _ _ _ _ eq1 lt1)

theorem fractInvNumLt (ac : AddCert) (fc : FloorCert) (bc : BoundCert) (sc : FractCert) (q : Rat) (h : rlt rzero q) :
    Int.lt (rfract ac (rinv q)).num q.num := by
  have hp := (intPosSign q.num).mpr ((ratPosSign q).mp h)
  have hq : rle rzero q := (ratNonnegSign q).mpr (Nat.le_of_lt ((ratPosSign q).mp h))
  let p : NNQ := ⟨q,hq⟩
  have hv := (invPos q hp).2
  have he : Int.ofNat (rinv q).den=q.num :=
    (congrArg Int.ofNat hv).trans (nnNumInt p)
  exact Eq.mp (congrArg (fun z : Int => Int.lt (rfract ac (rinv q)).num z) he) (fractNumLtDen ac fc bc sc (rinv q))
end GaussianRat.GRRatFractSupport
#print axioms GaussianRat.GRRatFractSupport.rfract
#print axioms GaussianRat.GRRatFractSupport.fractDen
#print axioms GaussianRat.GRRatFractSupport.fractNum
#print axioms GaussianRat.GRRatFractSupport.fractNumLtDen
#print axioms GaussianRat.GRRatFractSupport.fractInvNumLt
