import RatToNNMulSupport
namespace Peanlib.RatToNNInvSupport
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatProductBridge
open Peanlib.RatDivisionBridge Peanlib.NNRatInverseSupport Peanlib.NNRatLiftSupport Peanlib.NNRatSubSupport Peanlib.RatToNNMulSupport

theorem invNonpos (q : Rat) {n : Nat} (e : q.num=Int.negSucc n) : rle (rinv q) rzero := by
  have h : q.num<0 := Eq.mpr (congrArg (fun z : Int => Int.lt z 0) e) (intNegative n)
  have hq := invNeg q h
  apply (ratNonposSign _).mpr
  rw [hq.1]
  cases q.den <;> exact Nat.zero_le _

theorem liftInv (lc : LiftCert) (q : Rat) : nnTo (rinv q)=nninv (nnTo q) := by
  cases e : q.num with
  | ofNat n =>
    have hq := nonnegNatNum q n e
    let p : NNQ := ⟨q,hq⟩
    have e1 := liftRealize lc p
    have e2 := liftRealize lc (nninv p)
    change nnTo (nninv p).val=nninv (nnTo p.val)
    rw [e1]
    exact e2
  | negSucc n =>
    have hq : rle q rzero := (ratNonposSign q).mpr (by rw [e]; exact Nat.zero_le _)
    exact (toZero _ (invNonpos q e)).trans (congrArg nninv (toZero _ hq)).symm

theorem rmulComm (pc : ProductCert) (a b : Rat) : rmul pc a b=rmul pc b a :=
  (productNorm pc a b).trans ((congrArg₂ normSigned (intMulComm _ _) (Nat.mul_comm _ _)).trans (productNorm pc b a).symm)

theorem nnmulComm (pc : ProductCert) (a b : NNQ) : nnmul pc a b=nnmul pc b a := Subtype.ext (rmulComm pc a.val b.val)

theorem liftDiv (pc : ProductCert) (lc : LiftCert) (zc : ZeroScaleCert) (p q : Rat) (hp : rle rzero p) :
    nnTo (rdiv pc p q)=Peanlib.NNRatDivisionSupport.nndiv pc (nnTo p) (nnTo q) :=
  (liftMul pc lc zc p (rinv q) hp).trans (congrArg (nnmul pc (nnTo p)) (liftInv lc q))

theorem liftDiv' (pc : ProductCert) (lc : LiftCert) (zc : ZeroScaleCert) (p q : Rat) (hq : rle rzero q) :
    nnTo (rdiv pc p q)=Peanlib.NNRatDivisionSupport.nndiv pc (nnTo p) (nnTo q) := by
  have hqi : rle rzero (rinv q) := rinvNN (⟨q,hq⟩ : NNQ)
  exact (congrArg nnTo (rmulComm pc p (rinv q))).trans ((liftMul pc lc zc (rinv q) p hqi).trans
    ((nnmulComm pc (nnTo (rinv q)) (nnTo p)).trans (congrArg (nnmul pc (nnTo p)) (liftInv lc q))))
end Peanlib.RatToNNInvSupport
#print axioms Peanlib.RatToNNInvSupport.invNonpos
#print axioms Peanlib.RatToNNInvSupport.liftInv
#print axioms Peanlib.RatToNNInvSupport.rmulComm
#print axioms Peanlib.RatToNNInvSupport.nnmulComm
#print axioms Peanlib.RatToNNInvSupport.liftDiv
#print axioms Peanlib.RatToNNInvSupport.liftDiv'
