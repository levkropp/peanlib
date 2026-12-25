import IntIntervalCountSupport
import IntervalRatRatFloorSupport
import IntervalRatFloorArithmetic
import Lean.Util.CollectAxioms
namespace Peanlib.IntIntervalCount
open Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.NNRatCeilSupport Peanlib.RatFloorSupport
open Peanlib.SignedBits Peanlib.SignedDiv Peanlib.IntModEqCompletion
theorem iocModRatCF (S:NatSplitCert) (D:DvdCert) (pc:ProductCert) (fc:FloorCert) (sc:ScaleCert)
    (a b:Int) {r:Int} (hr:0<r) (v:Int) :
    Int.ofNat (iocModCount a b r v)=max (Rat.floor (rdiv pc (rint (b-v)) (rint r))-Rat.floor (rdiv pc (rint (a-v)) (rint r))) 0 := by
  cases r with
  | negSucc m=>cases hr
  | ofNat m=>
    change Int.ofNat (rawIocCountClean a b v m)=max (Rat.floor (rdiv pc (rint (b-v)) (rnat m))-Rat.floor (rdiv pc (rint (a-v)) (rnat m))) 0
    rw [iocCountConvertCF,floorDiv pc fc sc,floorDiv pc fc sc]
    exact countEndpointMaxCF S D a b v m (Nat.ne_of_gt (intNatLt.mp hr))

theorem icoModRatCF (S:NatSplitCert) (D:DvdCert) (pc:ProductCert) (fc:FloorCert) (sc:ScaleCert)
    (a b:Int) {r:Int} (hr:0<r) (v:Int) :
    Int.ofNat (icoModCount a b r v)=max (rceil (rdiv pc (rint (b-v)) (rint r))-rceil (rdiv pc (rint (a-v)) (rint r))) 0 := by
  cases r with
  | negSucc m=>cases hr
  | ofNat m=>
    change Int.ofNat (cleanIcoCount a m v (b-a).toNat)=max (rceil (rdiv pc (rint (b-v)) (rnat m))-rceil (rdiv pc (rint (a-v)) (rnat m))) 0
    rw [ceilDiv pc fc sc,ceilDiv pc fc sc]
    exact icoCountEndpointMaxCF S D a b v m (Nat.ne_of_gt (intNatLt.mp hr))

theorem iocDvdRatCF (S:NatSplitCert) (D:DvdCert) (pc:ProductCert) (fc:FloorCert) (sc:ScaleCert)
    (a b:Int) {r:Int} (hr:0<r) :
    Int.ofNat (iocDvdCount a b r)=max (Rat.floor (rdiv pc (rint b) (rint r))-Rat.floor (rdiv pc (rint a) (rint r))) 0 := by
  have E:=iocModRatCF S D pc fc sc a b hr 0
  rw [show b-0=b from addZeroCF b,show a-0=a from addZeroCF a] at E
  exact (congrArg Int.ofNat (iocDvdModCountCF a b r)).trans E

theorem icoDvdRatCF (S:NatSplitCert) (D:DvdCert) (pc:ProductCert) (fc:FloorCert) (sc:ScaleCert)
    (a b:Int) {r:Int} (hr:0<r) :
    Int.ofNat (icoDvdCount a b r)=max (rceil (rdiv pc (rint b) (rint r))-rceil (rdiv pc (rint a) (rint r))) 0 := by
  have E:=icoModRatCF S D pc fc sc a b hr 0
  rw [show b-0=b from addZeroCF b,show a-0=a from addZeroCF a] at E
  exact (congrArg Int.ofNat (icoDvdModCountCF a b r)).trans E

def iRatSub (a b:Int) : Rat:=rint (Int.sub (Int.mul a 1) (Int.mul b 1))
theorem iRatSubEqCF (a b:Int) : iRatSub a b=rint (a-b) := by
  change rint (a*1-b*1)=rint (a-b)
  rw [Peanlib.ZModInt.intMulOneCF,Peanlib.ZModInt.intMulOneCF]
theorem iocModRatExactCF (S:NatSplitCert) (D:DvdCert) (pc:ProductCert) (fc:FloorCert) (sc:ScaleCert)
    (a b:Int) {r:Int} (hr:0<r) (v:Int) :
    Int.ofNat (iocModCount a b r v)=max (Rat.floor (rdiv pc (iRatSub b v) (rint r))-Rat.floor (rdiv pc (iRatSub a v) (rint r))) 0 := by
  rw [iRatSubEqCF,iRatSubEqCF]
  exact iocModRatCF S D pc fc sc a b hr v

theorem icoModRatExactCF (S:NatSplitCert) (D:DvdCert) (pc:ProductCert) (fc:FloorCert) (sc:ScaleCert)
    (a b:Int) {r:Int} (hr:0<r) (v:Int) :
    Int.ofNat (icoModCount a b r v)=max (rceil (rdiv pc (iRatSub b v) (rint r))-rceil (rdiv pc (iRatSub a v) (rint r))) 0 := by
  rw [iRatSubEqCF,iRatSubEqCF]
  exact icoModRatCF S D pc fc sc a b hr v
end Peanlib.IntIntervalCount
#print axioms Peanlib.IntIntervalCount.iocModRatCF
#print axioms Peanlib.IntIntervalCount.icoModRatCF
#print axioms Peanlib.IntIntervalCount.iocDvdRatCF
#print axioms Peanlib.IntIntervalCount.icoDvdRatCF

#print axioms Peanlib.IntIntervalCount.iocModRatExactCF
#print axioms Peanlib.IntIntervalCount.icoModRatExactCF
