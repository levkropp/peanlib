import Cert
import IntDivGraph
namespace Peanlib.BinaryDvdAlias
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedQuad.Difference
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev C := Peanlib.CheckedQuadPort.certificate

theorem exactDvd : ∀ {m n:ZNum}, (∃ k:ZNum,n=ZNum.mul m k) ↔ ZNum.mod n m=.zero := by
  intro m n
  constructor
  · intro hd
    apply (zIntInjCF C.g _ _).mp
    exact (zModCF C.g n m).trans (Peanlib.SignedDiv.dvdRemZero _ _ ((zDvdCF C _ _).mpr hd))
  · intro hm
    apply (zDvdCF C _ _).mp
    have h : zInt n % zInt m=0 := (zModCF C.g n m).symm.trans (congrArg zInt hm)
    exact ⟨zInt n / zInt m, (Peanlib.SignedDiv.edivDecompose _ _).trans ((congrArg (fun r:Int=>r+zInt m*(zInt n/zInt m)) h).trans (Peanlib.SignedCongr.zeroAddCF _))⟩
end Peanlib.BinaryDvdAlias
#print axioms Peanlib.BinaryDvdAlias.exactDvd

