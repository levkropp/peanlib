import IntervalRatNNRatCeilSupport
import IntervalRatRatIntQuotSupport
import IntervalRatNNRatAdditionSupport
set_option linter.deprecated false
namespace Peanlib.RatFloorSupport
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatSignedNormalizeBridge
open Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatAdditionBridge Peanlib.NNRatCeilSupport
open Peanlib.IntervalRatSignedCongr Peanlib.IntervalRatSignedDiv

abbrev ScaleCert := ∀ r b g : Nat, r<b → 0<g → r*g<b*g
abbrev BoundCert := ∀ p n r d : Nat, r<d → (r+p)+(n+0)<(0+n)+(p+d)

theorem floorDef (cert : FloorCert) (q : Rat) : Rat.floor q=Int.ediv q.num (Int.ofNat q.den) := by
  change (if q.den=1 then q.num else Int.ediv q.num (Int.ofNat q.den))=Int.ediv q.num (Int.ofNat q.den)
  split
  · rename_i h
    rw [h]
    cases q.num with
    | ofNat n =>
      change Int.ofNat n=Int.ofNat (n/1)
      exact congrArg Int.ofNat ((cert n 1 (n/1) (Peanlib.IntervalRatSubgraphSupport.divGraph n 1) rfl).symm)
    | negSucc n =>
      change Int.negSucc n=Int.negSucc (n/1)
      exact congrArg Int.negSucc ((cert n 1 (n/1) (Peanlib.IntervalRatSubgraphSupport.divGraph n 1) rfl).symm)
  · rfl

theorem ceilDef (cert : FloorCert) (q : Rat) : rceil q=Int.neg (Int.ediv (Int.neg q.num) (Int.ofNat q.den)) :=
  congrArg Int.neg (floorDef cert (rneg q))

theorem edivScale (cert : ScaleCert) (z : Int) (b g : Nat) (hb : 0<b) (hg : 0<g) :
    Int.ediv (Int.mul z (Int.ofNat g)) (Int.ofNat (b*g)) = Int.ediv z (Int.ofNat b) := by
  obtain ⟨r,hr,hrlt,_⟩ := remRep z (Int.ofNat b) hb
  let t := Int.ediv z (Int.ofNat b)
  have hz : z=Int.add (Int.ofNat r) (Int.mul (Int.ofNat b) t) :=
    (edivDecompose z (Int.ofNat b)).trans (congrArg (fun u : Int => Int.add u (Int.mul (Int.ofNat b) t)) hr)
  have e : Int.mul z (Int.ofNat g)=Int.add (Int.ofNat (r*g)) (Int.mul (Int.ofNat (b*g)) t) := by
    exact (congrArg (fun u : Int => Int.mul u (Int.ofNat g)) hz).trans ((intAddScale _ _ g).trans
      (congrArg (Int.add (Int.ofNat (r*g))) ((intMulAssoc _ _ _).trans ((congrArg (Int.mul (Int.ofNat b)) (intMulComm t (Int.ofNat g))).trans (intMulAssoc _ _ _).symm))))
  have hbg : Int.ofNat (b*g)≠0 := fun e => Nat.not_lt_zero _ (Eq.mp (congrArg (fun w : Nat => 0<w) (Int.ofNat.inj e)) (Nat.mul_pos hb hg))
  exact (quotientRemainderUnique hbg e (Int.ofNat_nonneg _) (intNatLt.mpr (cert r b g hrlt hg))).1.symm

theorem floorScaled (fc : FloorCert) (sc : ScaleCert) (q : Rat) (g d : Nat) (n : Int) (hg : 0<g)
    (hn : Int.mul q.num (Int.ofNat g)=n) (hd : q.den*g=d) : Rat.floor q=Int.ediv n (Int.ofNat d) :=
  (floorDef fc q).trans ((edivScale sc q.num q.den g (denPos q) hg).symm.trans (congrArg₂ Int.ediv hn (congrArg Int.ofNat hd)))

theorem floorDiv (pc : ProductCert) (fc : FloorCert) (sc : ScaleCert) (n : Int) (d : Nat) :
    Rat.floor (rdiv pc (rint n) (rnat d))=Int.ediv n (Int.ofNat d) := by
  change Rat.floor (rdiv pc (rint n) (rint (Int.ofNat d)))=Int.ediv n (Int.ofNat d)
  rw [rdivInt pc n (Int.ofNat d)]
  by_cases hd : d=0
  · rw [hd]
    change Rat.floor (divSigned n 0)=Int.ediv n 0
    exact (congrArg Rat.floor (Peanlib.RatSignedNormalizeBridge.divZero n)).trans (Peanlib.IntervalRatSignedDiv.divZero n).symm
  · let q := normSigned n d
    have h := normScale n d hd
    exact floorScaled fc sc q (Nat.gcd n.natAbs d) d n h.1 h.2.1 ((Nat.mul_comm _ _).trans h.2.2)

theorem ceilDiv (pc : ProductCert) (fc : FloorCert) (sc : ScaleCert) (n : Int) (d : Nat) :
    rceil (rdiv pc (rint n) (rnat d))=Int.neg (Int.ediv (Int.neg n) (Int.ofNat d)) := by
  change rceil (rdiv pc (rint n) (rint (Int.ofNat d)))=Int.neg (Int.ediv (Int.neg n) (Int.ofNat d))
  rw [rdivInt pc n (Int.ofNat d)]
  by_cases hd : d=0
  · rw [hd]
    change rceil (divSigned n 0)=Int.neg (Int.ediv (Int.neg n) 0)
    exact (congrArg rceil (Peanlib.RatSignedNormalizeBridge.divZero n)).trans (congrArg Int.neg (Peanlib.IntervalRatSignedDiv.divZero (Int.neg n))).symm
  · let q := normSigned n d
    have h := normScale n d hd
    have hn : Int.mul (rneg q).num (Int.ofNat (Nat.gcd n.natAbs d))=Int.neg n :=
      (intNegMul _ _).trans (congrArg Int.neg h.2.1)
    have hd' : (rneg q).den*Nat.gcd n.natAbs d=d := (Nat.mul_comm _ _).trans h.2.2
    exact congrArg Int.neg (floorScaled fc sc (rneg q) _ d (Int.neg n) h.1 hn hd')

theorem floorUpper (fc : FloorCert) (bc : BoundCert) (q : Rat) :
    Int.lt q.num (Int.mul (Int.add (Rat.floor q) 1) (Int.ofNat q.den)) := by
  obtain ⟨r,hr,hrlt,_⟩ := remRep q.num (Int.ofNat q.den) (denPos q)
  let t := Int.mul (Int.ofNat q.den) (Int.ediv q.num (Int.ofNat q.den))
  have h : q.num=Int.add (Int.ofNat r) t :=
    (edivDecompose q.num (Int.ofNat q.den)).trans (congrArg (fun z : Int => Int.add z t) hr)
  have hu : Int.mul (Int.add (Rat.floor q) 1) (Int.ofNat q.den)=Int.add t (Int.ofNat q.den) := by
    rw [floorDef fc q]
    exact (intAddScale _ _ _).trans (congrArg₂ Int.add (intMulComm _ _) (show Int.mul 1 (Int.ofNat q.den)=Int.ofNat q.den from Int.one_mul _))
  have el : Peanis.Analysis.IntervalRatDifference.value (r+ipos t) (0+ineg t)=q.num :=
    (Peanis.Analysis.IntervalRatDifference.add r 0 (ipos t) (ineg t)).trans ((congrArg₂ Int.add (Peanis.Analysis.IntervalRatDifference.pos r) (decode t)).trans h.symm)
  have er : Peanis.Analysis.IntervalRatDifference.value (ipos t+q.den) (ineg t+0)=Int.mul (Int.add (Rat.floor q) 1) (Int.ofNat q.den) :=
    (Peanis.Analysis.IntervalRatDifference.add (ipos t) (ineg t) q.den 0).trans ((congrArg₂ Int.add (decode t) (Peanis.Analysis.IntervalRatDifference.pos q.den)).trans hu.symm)
  exact Eq.mp (congrArg₂ Int.lt el er) ((rawLt _ _ _ _).mpr (bc _ _ r q.den hrlt))
end Peanlib.RatFloorSupport
#print axioms Peanlib.RatFloorSupport.floorDef
#print axioms Peanlib.RatFloorSupport.ceilDef
#print axioms Peanlib.RatFloorSupport.edivScale
#print axioms Peanlib.RatFloorSupport.floorScaled
#print axioms Peanlib.RatFloorSupport.floorDiv
#print axioms Peanlib.RatFloorSupport.ceilDiv
#print axioms Peanlib.RatFloorSupport.floorUpper
