import GosperLiteral
import RatFLTAddArithmetic
import GosperProdArithmetic
import GosperEndPA
import Lean.Util.CollectAxioms
namespace Peanlib.GosperEndExact
open Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatAdditionBridge
open Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport Peanlib.RatSignedFractionAddSupport
set_option maxHeartbeats 4000000
abbrev ac : AddCert := RatFLTAddReplay.arithmetic.1
abbrev pc : ProductCert := GosperProdReplay.arithmetic
abbrev cc : CrossEqCert := RatFLTAddReplay.arithmetic.2.1
abbrev dc : DistribCert := RatFLTAddReplay.arithmetic.2.2

theorem normOne (z : Int) : normSigned z 1 = rint z :=
  normSignedCoprime z 1 (fun e => Nat.noConfusion e) (gcdOne z.natAbs)

theorem mulInt (a b : Int) : rmul pc (rint a) (rint b) = rint (Int.mul a b) :=
  (productNorm pc (rint a) (rint b)).trans (normOne _)

theorem addInt (a b : Int) : radd ac (rint a) (rint b) = rint (Int.add a b) := by
  exact (addFullNorm ac (rint a) (rint b)).trans ((congrArg (fun t => normSigned t 1) ((congrArg (fun t => Int.add t (Int.mul b 1)) (intMulOne a)).trans (congrArg (Int.add a) (intMulOne b)))).trans (normOne _))

theorem subInt (a b : Int) : rsub ac (rint a) (rint b) = rint (Int.sub a b) :=
  (subEqAddNeg ac _ _).trans (addInt a (Int.neg b))

theorem mulNat (a b : Nat) : rmul pc (rnat a) (rnat b) = rnat (a*b) := mulInt _ _
theorem addNat (a b : Nat) : radd ac (rnat a) (rnat b) = rnat (a+b) := addInt _ _
theorem subNat (a b : Nat) : rsub ac (rnat a) (rnat b) = rint (Int.sub (Int.ofNat a) (Int.ofNat b)) := subInt _ _

theorem divRepr (q : Rat) : divSigned q.num (Int.ofNat q.den) = q :=
  normSignedCoprime q.num q.den q.den_nz q.reduced

theorem divCrossSelf (a d : Int) (hd : d ≠ 0) :
    Int.mul (divSigned a d).num d = Int.mul a (Int.ofNat (divSigned a d).den) := by
  let x := divSigned a d
  obtain ⟨g,ga,gd⟩ := divScale a d hd
  calc
    Int.mul x.num d = Int.mul x.num (Int.mul g (Int.ofNat x.den)) := congrArg (Int.mul x.num) gd
    _ = Int.mul (Int.mul x.num g) (Int.ofNat x.den) := (intMulAssoc _ _ _).symm
    _ = Int.mul (Int.mul g x.num) (Int.ofNat x.den) := congrArg (fun v => Int.mul v (Int.ofNat x.den)) (intMulComm _ _)
    _ = Int.mul a (Int.ofNat x.den) := congrArg (fun v => Int.mul v (Int.ofNat x.den)) ga.symm

theorem negDiv (a d : Int) (hd : d ≠ 0) : rneg (divSigned a d) = divSigned (Int.neg a) d := by
  let x := divSigned a d
  have hx : Int.ofNat x.den ≠ 0 := ofNatNe x.den_nz
  have cross : Int.mul (Int.neg x.num) d = Int.mul (Int.neg a) (Int.ofNat x.den) :=
    (intNegMul _ _).trans ((congrArg Int.neg (divCrossSelf a d hd)).trans (intNegMul _ _).symm)
  exact (divRepr (rneg x)).symm.trans (divEqCross cc hx hd cross)

theorem subSame (a b d : Int) (hd : d ≠ 0) :
    rsub ac (divSigned a d) (divSigned b d) = divSigned (Int.sub a b) d := by
  rw [subEqAddNeg, negDiv b d hd]
  exact addRawSame ac cc dc a (Int.neg b) d

abbrev den (n : Nat) : Nat := 2*n*(n+1)

theorem positiveG (m : Nat) : cleanG ac pc m m = divSigned (Int.ofNat (m*Nat.centralBinom m)) (Int.ofNat (den m)) := by
  have diff : Int.sub (Int.ofNat (2*m)) (Int.ofNat m) = Int.ofNat m := by
    rw [Nat.two_mul]
    cases m with
    | zero => rfl
    | succ m =>
      change Int.subNatNat (m.succ+m.succ) m.succ = Int.ofNat m.succ
      unfold Int.subNatNat
      rw [Peanlib.Compare.subZero (Nat.le_add_right m.succ m.succ)]
      exact congrArg Int.ofNat (Peanlib.Compare.undo m.succ m.succ)
  have hs : rsub ac (rmul pc (rnat 2) (rnat m)) (rnat m) = rnat m := by
    rw [mulNat, subNat]
    exact congrArg rint diff
  unfold cleanG
  rw [Nat.sub_self, Nat.centralBinom_zero, mulNat, Nat.mul_one, hs, mulNat, mulNat 2 m, addNat, mulNat]
  exact (rdivInt pc _ _).trans (congrArg (fun t : Nat => divSigned (Int.ofNat t) (Int.ofNat (den m))) (Nat.mul_comm _ _))

theorem negativeG (m : Nat) : cleanG ac pc m 0 = divSigned (Int.neg (Int.ofNat (m*Nat.centralBinom m))) (Int.ofNat (den m)) := by
  have hs : rsub ac (rmul pc (rnat 2) (rnat 0)) (rnat m) = rint (Int.neg (Int.ofNat m)) := by
    rw [mulNat 2 0, Nat.mul_zero, subNat]
    have e : Int.sub (Int.ofNat 0) (Int.ofNat m) = Int.neg (Int.ofNat m) := by cases m <;> rfl
    exact congrArg rint e
  unfold cleanG
  rw [Nat.sub_zero, Nat.centralBinom_zero, mulNat, Nat.one_mul, hs, mulNat 2 m, addNat, mulNat]
  rw [show rmul pc (rnat (Nat.centralBinom m)) (rint (Int.neg (Int.ofNat m))) = rint (Int.neg (Int.ofNat (m*Nat.centralBinom m))) from
      (mulInt _ _).trans (congrArg rint ((intMulNeg _ _).trans (congrArg Int.neg (congrArg Int.ofNat (Nat.mul_comm _ _)))))]
  exact rdivInt pc _ _

theorem exactEndpoint : CleanEnd ac pc := by
  intro n
  let m := n+1
  let C := Nat.centralBinom m
  let A := m*C
  let D := den m
  have hm : 0 < m := Nat.succ_pos n
  have hd : D ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) hm) (Nat.succ_pos m))
  have hE : n+2 ≠ 0 := fun e => Nat.noConfusion e
  rw [positiveG, negativeG, subSame _ _ _ (ofNatNe hd), addNat]
  rw [show Int.sub (Int.ofNat A) (Int.neg (Int.ofNat A)) = Int.ofNat (A+A) from congrArg (Int.add (Int.ofNat A)) (negNegOfNat A)]
  change divSigned (Int.ofNat (A+A)) (Int.ofNat D) = rdiv pc (rint (Int.ofNat C)) (rint (Int.ofNat (n+2)))
  rw [rdivInt]
  apply divEqCross cc (ofNatNe hd) (ofNatNe hE)
  change Int.ofNat ((A+A)*(n+2)) = Int.ofNat (C*D)
  exact congrArg Int.ofNat ((endLawAll n C).trans (Nat.mul_comm D C))

#print axioms Nat.succ_ne_zero
#print axioms normSignedCoprime
#print axioms gcdOne
#print axioms ac
#print axioms pc
#print axioms cc
#print axioms dc
#print axioms normOne
#print axioms mulInt
#print axioms addInt
#print axioms subInt
#print axioms divCrossSelf
#print axioms negDiv
#print axioms subSame
#print axioms positiveG
#print axioms negativeG
#print axioms exactEndpoint
end Peanlib.GosperEndExact


