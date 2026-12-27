import Arithmetic
import CleanRatAdd
import CloudPowReplay
import RatPowerSupport
import NNRatSignedAbsSupport
import RatFloorSupport
import Mathlib.NumberTheory.DiophantineApproximation.Basic
namespace Peanlib.CloudRatApproxRecovery
open Peanlib.Compare Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatProductBridge Peanlib.RatAdditionBridge Peanlib.RatSignedNormalizeBridge Peanlib.CloudRawFrac Peanlib.RatPowerSupport Peanlib.NNRatSignedAbsSupport Peanlib.RatDivisionBridge Peanlib.NNRatCeilSupport Peanlib.RatFloorSupport Peanlib.SignedCongr Peanlib.SignedDiv
open Peanis.Analysis.Difference
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.deprecated false
abbrev ac := Peanlib.CleanRatAdd.ac
abbrev pc := Peanlib.CleanRatAdd.pc
abbrev wc : PowCert := CloudPowReplay.exportedNegative
abbrev absCert : AbsCert := Replay.arithmetic.2.2.1
abbrev scaleCert : ScaleCert := Replay.arithmetic.2.2.2.1
theorem floorCert : FloorCert := by
 intro n d q h hd
 subst d
 obtain ⟨r,hr,e⟩:=h.2 (Nat.succ_pos 0)
 have er: r=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
 rw [er,Nat.one_mul,Nat.add_zero] at e
 exact e
theorem scaleValue (z:Int)(d:Nat) : value (ipos z*d) (ineg z*d)=Int.mul z (Int.ofNat d) :=
 (scale d (ipos z) (ineg z)).trans (congrArg (fun w=>Int.mul w (Int.ofNat d)) (decode z))
theorem rawSubValue (a b:Rat) : value (crossLeft a b) (crossRight a b)=rawSubNum a b := by
 unfold crossLeft crossRight
 have h1:=scaleValue a.num b.den
 have h2:=scaleValue (Int.neg b.num) a.den
 rw [(negCoords b.num).1,(negCoords b.num).2] at h2
 exact (Peanis.Analysis.Difference.add _ _ _ _).trans ((congrArg₂ Int.add h1 h2).trans (rawSubEq a b).symm)
theorem zeroGapDen (a b:Rat) (h:(rawSubNum a b).natAbs=0) : b.den=a.den := by
 have hz:=natAbsZero h
 have eq : crossLeft a b=crossRight a b := by
  have e := (Peanis.Analysis.Difference.eq (crossLeft a b) (crossRight a b) 0 0).mp ((rawSubValue a b).trans hz)
  rw [Nat.add_zero] at e
  exact e
 have ev:= (Peanis.Analysis.Difference.eq (ipos a.num*b.den) (ineg a.num*b.den) (ipos b.num*a.den) (ineg b.num*a.den)).mpr eq
 have hab:=Peanlib.CleanRatAdd.ratEqCross a b ((scaleValue a.num b.den).symm.trans (ev.trans (scaleValue b.num a.den)))
 exact congrArg Rat.den hab.symm
theorem gapBounds (a b:Rat) :
 crossLeft a b ≤ crossRight a b+(rawSubNum a b).natAbs ∧
 crossRight a b ≤ crossLeft a b+(rawSubNum a b).natAbs := by
 let z:=rawSubNum a b
 have eq := (Peanis.Analysis.Difference.eq (crossLeft a b) (crossRight a b) (ipos z) (ineg z)).mp ((rawSubValue a b).trans (decode z).symm)
 have h1 : crossLeft a b ≤ crossRight a b+ipos z := eq ▸ Nat.le_add_right _ _
 have h2 : crossRight a b ≤ crossLeft a b+ineg z := eq.symm ▸ Nat.le_add_right _ _
 rw [absCoord]
 exact ⟨Nat.le_trans h1 (Nat.add_le_add_left (Nat.le_add_right _ _) _),
  Nat.le_trans h2 (Nat.add_le_add_left (Nat.le_add_left _ _) _)⟩
theorem rhsFields (e:Nat)(he:0 < e) :
 (rdiv pc rone (rpow wc (rnat e) 2)).num=1 ∧
 (rdiv pc rone (rpow wc (rnat e) 2)).den=e*e := by
 let sq:=rpow wc (rnat e) 2
 have hn:sq.num=Int.ofNat (e*e) := by
  change Int.ofNat (Nat.pow e 2)=Int.ofNat (e*e)
  change Int.ofNat ((1*e)*e)=Int.ofNat (e*e)
  rw [Nat.one_mul]
 have hd:sq.den=1 := rfl
 have hp:0 < sq.num := hn.symm ▸ (intNatLt.mpr (Nat.mul_pos he he))
 have hf:=invPos sq hp
 have hr : rdiv pc rone sq=rinv sq := Peanlib.CleanRatAdd.mulOne (rinv sq)
 rw [hr,hf.1,hf.2,hd,hn]
 exact ⟨rfl,rfl⟩
abbrev Good (a b:Rat) : Prop := rlt (rabs (rsub ac a b)) (rdiv pc rone (rpow wc (rnat b.den) 2))
theorem distance (a b:Rat)(h:Good a b) :
 b.den ≤ a.den ∧ crossLeft a b < crossRight a b+a.den ∧ crossRight a b < crossLeft a b+a.den := by
 let t:=rsub ac a b
 let g:=(rawSubNum a b).natAbs
 have hs:=absFields absCert t
 have hr:=rhsFields b.den (denPos b)
 have hlt := (ratLtCross _ _).mp h
 change ipos (rabs t).num * (rdiv pc rone (rpow wc (rnat b.den) 2)).den +
   ineg (rdiv pc rone (rpow wc (rnat b.den) 2)).num*(rabs t).den <
   ineg (rabs t).num*(rdiv pc rone (rpow wc (rnat b.den) 2)).den+
   ipos (rdiv pc rone (rpow wc (rnat b.den) 2)).num*(rabs t).den at hlt
 rw [hs.1,hs.2,hr.1,hr.2] at hlt
 change t.num.natAbs*(b.den*b.den)+0*t.den < 0*(b.den*b.den)+1*t.den at hlt
 rw [Nat.zero_mul,Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.zero_add] at hlt
 have hcross:=congrArg Int.natAbs (subCross ac a b)
 rw [absMul,absMul,absMul] at hcross
 change t.num.natAbs*a.den*b.den=g*t.den at hcross
 have hmul : (g*b.den) < a.den := Replay.arithmetic.2.2.2.2 t.num.natAbs b.den a.den g t.den (denPos a)
   ((mulAssoc _ _ _).symm ▸ hlt) hcross
 exact Replay.arithmetic.1 g b.den a.den _ _ (denPos b) hmul (zeroGapDen a b) (gapBounds a b).1 (gapBounds a b).2
theorem limitUpper (x b:Int)(e d:Nat)
 (h:ineg x*e+ipos b*d < ipos x*e+ineg b*d+d) :
 Int.lt (Int.mul b (Int.ofNat d)) (Int.add (Int.mul x (Int.ofNat e)) (Int.ofNat d)) := by
 have ha:=scaleValue b d
 have hb : value (ipos x*e+d) (ineg x*e+0)=Int.add (Int.mul x (Int.ofNat e)) (Int.ofNat d) :=
  (Peanis.Analysis.Difference.add _ _ d 0).trans (congrArg₂ Int.add (scaleValue x e) (pos d))
 have hn: ipos b*d+(ineg x*e+0) < ineg b*d+(ipos x*e+d) := by
  rw [Nat.add_zero,Nat.add_comm (ipos b*d) (ineg x*e),←Nat.add_assoc,Nat.add_comm (ineg b*d) (ipos x*e)] at *
  exact h
 exact Eq.mp (congrArg₂ Int.lt ha hb) ((rawLt _ _ _ _).mpr hn)
theorem floorGraph (t:Rat)(g d:Nat)(z:Int)(hg:0 < g)
 (hn:Int.mul t.num (Int.ofNat g)=z)(hd:t.den*g=d)
 : ∃ r:Nat,r < d ∧ z=Int.add (Int.ofNat r) (Int.mul (Int.ofNat d) (Rat.floor t)) := by
 have dp:0 < d := hd ▸ Nat.mul_pos (denPos t) hg
 have hf:=floorScaled floorCert scaleCert t g d z hg hn hd
 obtain ⟨r,hr,hrlt,_⟩:=remRep z (Int.ofNat d) dp
 refine ⟨r,hrlt,?_⟩
 exact (edivDecompose z (Int.ofNat d)).trans (congrArg₂ Int.add hr (congrArg (Int.mul (Int.ofNat d)) hf.symm))
theorem roundBound (b f:Int)(d r:Nat)(hr:r < d)
 (h:Int.lt (Int.mul b (Int.ofNat d))
   (Int.add (Int.add (Int.ofNat r) (Int.mul (Int.ofNat d) f)) (Int.ofNat d))) :
 ipos b+ineg f ≤ ineg b+ipos f+1 := by
 have ea:=scaleValue b d
 have eb := (scaleValue f d).trans (intMulComm _ _)
 have ec : value (r+ipos f*d) (0+ineg f*d)=Int.add (Int.ofNat r) (Int.mul (Int.ofNat d) f) :=
  (Peanis.Analysis.Difference.add r 0 _ _).trans (congrArg₂ Int.add (pos r) eb)
 have ed : value (r+ipos f*d+d) (0+ineg f*d+0)=Int.add (Int.add (Int.ofNat r) (Int.mul (Int.ofNat d) f)) (Int.ofNat d) :=
  (Peanis.Analysis.Difference.add _ _ d 0).trans (congrArg₂ Int.add ec (pos d))
 have hx := (rawLt _ _ _ _).mp (Eq.mpr (congrArg₂ Int.lt ea ed) h)
 have hnat : (ipos b+ineg f)*d < (ineg b+ipos f+1)*d+r := by
  change ipos b*d+(0+ineg f*d+0) < ineg b*d+(r+ipos f*d+d) at hx
  conv at hx => lhs; simp only [Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  conv at hx => rhs; simp only [Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  conv_lhs=>simp only [Peanlib.CloudRawFrac.natAddMul,Nat.mul_add,Nat.one_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  conv_rhs=>simp only [Peanlib.CloudRawFrac.natAddMul,Nat.mul_add,Nat.one_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  exact hx
 exact Replay.arithmetic.2.1 (ipos b) (ineg b) (ipos f) (ineg f) d r hr hnat
theorem upperFromRound (b f:Int)(h:ipos b+ineg f ≤ ineg b+ipos f+1) : Int.le b (Int.add f 1) := by
 have ef:value (ipos f+1) (ineg f+0)=Int.add f 1 :=
  (Peanis.Analysis.Difference.add _ _ 1 0).trans (congrArg₂ Int.add (decode f) (pos 1))
 have e := (Peanis.Analysis.Difference.le (ipos b) (ineg b) (ipos f+1) (ineg f+0)).mpr (by rw [Nat.add_zero,←Nat.add_assoc];exact h)
 exact Eq.mp (congrArg₂ Int.le (decode b) ef) e
theorem lowerFromRound (b f:Int)(h:ipos (Int.neg b)+ineg f ≤ ineg (Int.neg b)+ipos f+1) : Int.le (Int.sub (Int.neg f) 1) b := by
 rw [(negCoords b).1,(negCoords b).2] at h
 have ef : value (ineg f+0) (ipos f+1)=Int.sub (Int.neg f) 1 := by
  have h1 : value (ineg f) (ipos f)=Int.neg f := by
   rw [←(negCoords f).1,←(negCoords f).2]
   exact decode _
  exact (Peanis.Analysis.Difference.add _ _ 0 1).trans (congrArg₂ Int.add h1 (neg 0))
 have e := (Peanis.Analysis.Difference.le _ _ (ipos b) (ineg b)).mpr (by
   change ineg f+0+ineg b ≤ ipos f+1+ipos b
   rw [Nat.add_zero]
   conv_lhs=>simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
   conv_rhs=>simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
   conv at h => lhs; simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
   conv at h => rhs; simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
   exact h)
 exact Eq.mp (congrArg₂ Int.le ef (decode b)) e
theorem exactApprox : ∀ {ξ q : Rat}, Good ξ q → q.den ≤ ξ.den ∧ Int.le (Int.sub (rceil (rmul pc ξ (rnat q.den))) 1) q.num ∧ Int.le q.num (Int.add (Rat.floor (rmul pc ξ (rnat q.den))) 1) := by
 intro a b h
 let t:=rmul pc a (rnat b.den)
 let z:=Int.mul a.num (Int.ofNat b.den)
 let g:=g1 a (rnat b.den)*g2 a (rnat b.den)
 have gs:=productScale pc a (rnat b.den)
 have hg:0 < g := Nat.mul_pos (g1Pos a (rnat b.den)) (g2Pos a (rnat b.den))
 have hn:Int.mul t.num (Int.ofNat g)=z := gs.1
 have hd:t.den*g=a.den := (Nat.mul_comm _ _).trans (gs.2.trans (Nat.mul_one _))
 have dist:=distance a b h
 have hu:=limitUpper a.num b.num b.den a.den dist.2.2
 have hl:ineg (Int.neg a.num)*b.den+ipos (Int.neg b.num)*a.den < ipos (Int.neg a.num)*b.den+ineg (Int.neg b.num)*a.den+a.den := by
  rw [(negCoords a.num).1,(negCoords a.num).2,(negCoords b.num).1,(negCoords b.num).2]
  exact dist.2.1
 have huNeg:=limitUpper (Int.neg a.num) (Int.neg b.num) b.den a.den hl
 rw [intNegMul a.num _] at huNeg
 obtain ⟨r,hr,hgraph⟩:=floorGraph t g a.den z hg hn hd
 obtain ⟨r2,hr2,hgraph2⟩:=floorGraph (rneg t) g a.den (Int.neg z) hg ((intNegMul _ _).trans (congrArg Int.neg hn)) hd
 have up : ipos b.num+ineg (Rat.floor t) ≤ ineg b.num+ipos (Rat.floor t)+1 := by
  apply roundBound b.num (Rat.floor t) a.den r hr
  change Int.lt (Int.mul b.num (Int.ofNat a.den)) (Int.add z (Int.ofNat a.den)) at hu
  rw [hgraph] at hu
  exact hu
 have lo : ipos (Int.neg b.num)+ineg (Rat.floor (rneg t)) ≤ ineg (Int.neg b.num)+ipos (Rat.floor (rneg t))+1 := by
  apply roundBound (Int.neg b.num) (Rat.floor (rneg t)) a.den r2 hr2
  change Int.lt (Int.mul (Int.neg b.num) (Int.ofNat a.den)) (Int.add (Int.neg z) (Int.ofNat a.den)) at huNeg
  rw [hgraph2] at huNeg
  exact huNeg
 exact ⟨dist.1,lowerFromRound _ _ lo,upperFromRound _ _ up⟩
#print axioms floorCert
#print axioms distance
#print axioms rhsFields
#print axioms floorGraph
#print axioms roundBound
#print axioms lowerFromRound
#print axioms upperFromRound
#print axioms exactApprox
end Peanlib.CloudRatApproxRecovery
