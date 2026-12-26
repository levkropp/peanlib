import GRRatIntDivGraph
import GRNNRatDivisionSupport
namespace GaussianRat.GRRatIntQuotSupport
open GaussianRat.RatCoreBridge GaussianRat.RatSignedNormalizeBridge GaussianRat.RatProductBridge GaussianRat.RatDivisionBridge GaussianRat.SignedDiv

theorem castDivExact (cert : ProductCert) (a b : Int) (h : b∣a) :
    rint (Int.ediv a b)=rdiv cert (rint a) (rint b) := by
  by_cases hb : b=0
  · have hd : Int.ediv a b=0 := (congrArg (Int.ediv a) hb).trans (GaussianRat.SignedDiv.divZero a)
    exact (congrArg rint hd).trans ((rdivInt cert a b).trans ((congrArg (divSigned a) hb).trans (GaussianRat.RatSignedNormalizeBridge.divZero a))).symm
  · have hd := (divDenOneIff a b hb).mpr h
    obtain ⟨c,hn,hden⟩ := divScale a b hb
    have he : b=c := hden.trans ((congrArg (Int.mul c) (congrArg Int.ofNat hd)).trans (intMulOne c))
    have hn' : a=Int.mul b (divSigned a b).num :=
      hn.trans (congrArg (fun z : Int => Int.mul z (divSigned a b).num) he.symm)
    have hq : Int.ediv a b=(divSigned a b).num := quotientUniqueExact hb hn'
    exact (show rint (Int.ediv a b)=divSigned a b from ratFields hq hd.symm).trans (rdivInt cert a b).symm

theorem castNatDivExact (cert : ProductCert) (a b : Nat) (h : b∣a) :
    rnat (a/b)=rdiv cert (rnat a) (rnat b) := by
  have e : (Int.ofNat b)∣(Int.ofNat a) := by
    obtain ⟨k,hk⟩ := h
    exact ⟨Int.ofNat k, congrArg Int.ofNat hk⟩
  exact castDivExact cert (Int.ofNat a) (Int.ofNat b) e
end GaussianRat.GRRatIntQuotSupport
#print axioms GaussianRat.GRRatIntQuotSupport.castDivExact
#print axioms GaussianRat.GRRatIntQuotSupport.castNatDivExact
