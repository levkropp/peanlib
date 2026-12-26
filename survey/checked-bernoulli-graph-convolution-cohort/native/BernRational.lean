import BernGraph
import BernRatPriorArithmetic
import RatSignedFractionAddSupport
namespace Peanlib.BernRational
open Peanlib.BernGraph Peanlib.BernoulliMirror Peanlib.BernoulliRecursion
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge
open Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport Peanlib.RatSignedFractionAddSupport
open RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev cross : CrossEqCert := BernRatPriorReplay.arithmetic.2.1
abbrev dc : DistribCert := BernRatPriorReplay.arithmetic.2.2
abbrev frac (z:Int)(d:Nat):Rat := divSigned z (Int.ofNat d)
theorem natNZ {d:Nat}(hd:0<d):Int.ofNat d≠0 := ofNatNe (Nat.ne_of_gt hd)
theorem oneFrac (z:Int):frac z 1=rint z := normSignedCoprime z 1 (fun h=>Nat.noConfusion h) (gcdOne z.natAbs)
theorem asFrac (q:Rat):frac q.num q.den=q := normSignedCoprime q.num q.den q.den_nz q.reduced
theorem negFrac (a:Int)(d:Nat)(hd:0<d):rneg (frac a d)=frac (Int.neg a) d := by
  let q:=frac a d
  obtain ⟨g,ga,gd⟩:=divScale a (Int.ofNat d) (natNZ hd)
  change a=Int.mul g q.num at ga
  change Int.ofNat d=Int.mul g (Int.ofNat q.den) at gd
  have he : Int.mul (Int.neg q.num) (Int.ofNat d)=Int.mul (Int.neg a) (Int.ofNat q.den) := by
    calc
      _ = Int.neg (Int.mul q.num (Int.ofNat d)) := intNegMul _ _
      _ = Int.neg (Int.mul q.num (Int.mul g (Int.ofNat q.den))) := congrArg (fun t=>Int.neg (Int.mul q.num t)) gd
      _ = Int.neg (Int.mul (Int.mul q.num g) (Int.ofNat q.den)) := congrArg Int.neg (intMulAssoc _ _ _).symm
      _ = Int.neg (Int.mul (Int.mul g q.num) (Int.ofNat q.den)) := congrArg (fun t=>Int.neg (Int.mul t (Int.ofNat q.den))) (intMulComm _ _)
      _ = Int.neg (Int.mul a (Int.ofNat q.den)) := congrArg (fun t=>Int.neg (Int.mul t (Int.ofNat q.den))) ga.symm
      _ = _ := (intNegMul _ _).symm
  exact (asFrac (rneg q)).symm.trans (divEqCross cross (ofNatNe q.den_nz) (natNZ hd) he)
theorem addFrac (a b:Int)(d:Nat):radd ac (frac a d) (frac b d)=frac (Int.add a b) d := addRawSame ac cross dc a b (Int.ofNat d)
theorem subFrac (a b:Int)(d:Nat)(h:0<d):rsub ac (frac a d) (frac b d)=frac (Int.sub a b) d := by
  rw [subEqAddNeg,negFrac b d h,addFrac]
  rfl
theorem natFrac (n:Nat):rnat n=frac (Int.ofNat n) 1 := (oneFrac _).symm
theorem subNatAddOne (n k:Nat)(h:k≤n):radd ac (rsub ac (rnat n) (rnat k)) rone=rnat (n-k+1) := by
  rw [natFrac n,natFrac k,subFrac _ _ 1 Nat.zero_lt_one]
  change radd ac (frac (Int.sub (Int.ofNat n) (Int.ofNat k)) 1) (rnat 1)=rnat (n-k+1)
  rw [natFrac 1,addFrac,natFrac (n-k+1)]
  have hs : Int.sub (Int.ofNat n) (Int.ofNat k)=Int.ofNat (n-k) := by
    exact (as_sub _ _).symm.trans (((eq n k (n-k) 0).mpr ((Nat.add_zero _).trans ((Peanlib.Compare.addSub h).symm))).trans (pos _))
  rw [hs]; rfl
theorem chooseNative (n i:Nat):Nat.choose n i=chooseNat n i := by
  induction n generalizing i with
  | zero=>cases i <;> rfl
  | succ n ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg₂ Nat.add (ih i) (ih i.succ)
theorem coefficientFraction (n i:Nat)(hi:i<n):cleanCoeff n i=frac (Int.ofNat (chooseNat n i)) (n-i+1) := by
  unfold cleanCoeff
  rw [subNatAddOne n i (Nat.le_of_lt hi),natFrac (Nat.choose n i),natFrac (n-i+1)]
  rw [divRaw pc cross]
  change divSigned (Int.mul (Int.ofNat (Nat.choose n i)) 1) (Int.mul 1 (Int.ofNat (n-i+1))) = _
  rw [intMulOne,intMulComm 1,intMulOne,chooseNative]
theorem scaledTerm (n i c:Nat)(u:Int)
    (hi:i<n)(hc:c*facNat i.succ=facNat n*chooseNat n.succ i)
    (ha:(n-i+1)*chooseNat n.succ i=(n+1)*chooseNat n i):
    rmul pc (cleanCoeff n i) (frac u (facNat i.succ))=frac (Int.mul (Int.ofNat c) u) (facNat n.succ) := by
  rw [coefficientFraction n i hi,mulRaw pc cross]
  apply divEqCross cross
  · exact natNZ (Nat.mul_pos (Nat.succ_pos _) (facPos _))
  · exact natNZ (facPos _)
  have e : chooseNat n i*facNat n.succ = c*((n-i+1)*facNat i.succ) := by
    calc
      _ = ((n+1)*chooseNat n i)*facNat n := by
        change chooseNat n i*((n+1)*facNat n)=_
        rw [Peanlib.Compare.mulSwap (chooseNat n i) (n+1),← Peanlib.Compare.mulAssoc]
      _ = ((n-i+1)*chooseNat n.succ i)*facNat n := by rw [ha]
      _ = (n-i+1)*(facNat n*chooseNat n.succ i) := by rw [Peanlib.Compare.mulAssoc, Nat.mul_comm (chooseNat n.succ i) (facNat n)]
      _ = (n-i+1)*(c*facNat i.succ) := by rw [hc]
      _ = _ := by rw [Peanlib.Compare.mulSwap (n-i+1) c]
  change Int.mul (Int.mul (Int.ofNat (chooseNat n i)) u) (Int.ofNat (facNat n.succ)) =
    Int.mul (Int.mul (Int.ofNat c) u) (Int.ofNat ((n-i+1)*facNat i.succ))
  calc
    _ = Int.mul (Int.ofNat (chooseNat n i*facNat n.succ)) u := by
      rw [intMulAssoc,intMulComm u,← intMulAssoc]; rfl
    _ = Int.mul (Int.ofNat (c*((n-i+1)*facNat i.succ))) u := congrArg (fun v=>Int.mul (Int.ofNat v) u) e
    _ = _ := by
      rw [intMulAssoc,intMulComm u,← intMulAssoc]; rfl
end Peanlib.BernRational
#print axioms Peanlib.BernRational.negFrac
#print axioms Peanlib.BernRational.subFrac
#print axioms Peanlib.BernRational.coefficientFraction
#print axioms Peanlib.BernRational.scaledTerm

#print axioms Peanlib.BernRational.subNatAddOne
#print axioms Peanlib.BernRational.oneFrac
