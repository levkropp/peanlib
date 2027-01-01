import GosperStepLiteral
import GosperStepPA
import GosperEndpoint
import Lean.Util.CollectAxioms
namespace Peanlib.GosperStepExact
open Peanlib.GosperEndExact Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatAdditionBridge
open Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport Peanlib.RatSignedFractionAddSupport Peanlib.SignedEncoding
set_option maxHeartbeats 4000000

theorem gGeneral (n j : Nat) : cleanG ac pc n j =
    divSigned (Int.mul (Int.ofNat (Nat.centralBinom j * Nat.centralBinom (n-j)))
      (Int.sub (Int.ofNat (2*j)) (Int.ofNat n))) (Int.ofNat (den n)) := by
  unfold cleanG
  rw [mulNat (Nat.centralBinom j) (Nat.centralBinom (n-j)), mulNat 2 j, subNat,
    mulNat 2 n, addNat n 1, mulNat (2*n) (n+1)]
  rw [show rmul pc (rnat (Nat.centralBinom j * Nat.centralBinom (n-j))) (rint (Int.sub (Int.ofNat (2*j)) (Int.ofNat n))) =
    rint (Int.mul (Int.ofNat (Nat.centralBinom j * Nat.centralBinom (n-j))) (Int.sub (Int.ofNat (2*j)) (Int.ofNat n))) from mulInt _ _]
  exact rdivInt pc _ _

theorem subNatOfLE (n i : Nat) (h : i ≤ n) : rsub ac (rnat n) (rnat i) = rnat (n-i) := by
  rw [subNat]
  have e : Int.sub (Int.ofNat n) (Int.ofNat i) = Int.ofNat (n-i) := by
    apply (Peanis.Analysis.Difference.as_sub n i).symm.trans
    unfold Peanis.Analysis.Difference.value Int.subNatNat
    rw [Peanlib.Compare.subZero h]
  exact congrArg rint e

theorem quotientNat (a b c : Nat) (hb : b ≠ 0) (h : b*c=a) : rdiv pc (rnat a) (rnat b) = rnat c := by
  change rdiv pc (rint (Int.ofNat a)) (rint (Int.ofNat b)) = rnat c
  rw [rdivInt]
  have e : divSigned (Int.ofNat a) (Int.ofNat b) = divSigned (Int.ofNat c) (Int.ofNat 1) := by
    apply divEqCross cc (ofNatNe hb) (ofNatNe (fun e=>Nat.noConfusion e))
    change Int.ofNat (a*1) = Int.ofNat (c*b)
    exact congrArg Int.ofNat ((Nat.mul_one a).trans (h.symm.trans (Nat.mul_comm b c)))
  exact e.trans (divRepr (rnat c))

theorem scaledDiff (a b c : Nat) : decode ⟨a*c,b*c⟩ = Int.mul (Int.ofNat c) (Int.sub (Int.ofNat a) (Int.ofNat b)) :=
  (Peanis.Analysis.Difference.scale c a b).trans ((congrArg (fun x => Int.mul x (Int.ofNat c)) (Peanis.Analysis.Difference.as_sub a b)).trans (intMulComm _ _))

theorem signedScalar (m i A B T : Nat)
    (law : (2*i)*B + T + m*A = (2*(i+1))*A + m*B) :
    Int.sub (Int.mul (Int.ofNat A) (Int.sub (Int.ofNat (2*(i+1))) (Int.ofNat m)))
            (Int.mul (Int.ofNat B) (Int.sub (Int.ofNat (2*i)) (Int.ofNat m))) = Int.ofNat T := by
  let P : Code := ⟨(2*(i+1))*A,m*A⟩
  let Q : Code := ⟨(2*i)*B,m*B⟩
  let L := rawAdd P (rawNeg Q)
  have eq : Eqv L (natCode T) := by
    change ((2*(i+1))*A + m*B) + 0 = (m*A + (2*i)*B) + T
    rw [Nat.add_zero]
    exact law.symm.trans ((Nat.add_comm _ _).trans (Nat.add_assoc _ _ _).symm)
  have left : decode L = Int.sub (Int.mul (Int.ofNat A) (Int.sub (Int.ofNat (2*(i+1))) (Int.ofNat m)))
      (Int.mul (Int.ofNat B) (Int.sub (Int.ofNat (2*i)) (Int.ofNat m))) :=
    add_correct P (rawNeg Q) (scaledDiff _ _ _) (neg_correct Q (scaledDiff _ _ _))
  exact left.symm.trans (((eqv_iff L (natCode T)).mp eq).trans (natCode_correct T))

theorem exactStep : CleanStep ac pc := by
  intro n i h
  let k := n-i
  let m := n+1
  let U := Nat.centralBinom i
  let V := Nat.centralBinom k
  let X := Nat.centralBinom (i+1)
  let Y := Nat.centralBinom (k+1)
  let D := den m
  have hk : i+k=n := Peanlib.Compare.addSub h
  have hk0 : m-(i+1)=k := Nat.succ_sub_succ n i
  have hk1 : m-i=k+1 := (Peanlib.Compare.readSub ((Nat.add_succ i k).trans (congrArg Nat.succ hk))).symm
  have hsum : i+1+k=n+1 := (Nat.succ_add i k).trans (congrArg Nat.succ hk)
  have hd : D ≠ 0 := fun e => Nat.not_lt_zero 0 (e ▸ Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos n)) (Nat.succ_pos m))
  have hiNZ : i+1 ≠ 0 := fun e => Nat.noConfusion e
  have hkNZ : k+1 ≠ 0 := fun e => Nat.noConfusion e
  obtain ⟨ci,hi⟩ := centralWitness i
  obtain ⟨ck,hk'⟩ := centralWitness k
  have law := stepPA n i k U V X Y ci ck hsum (centralGraph i) (centralGraph k) (centralGraph (i+1)) (centralGraph (k+1)) hi hk'
  have hprod : (k+1)*(ci*ck)=ci*V := by
    change (k+1)*(ci*ck)=ci*Nat.centralBinom k
    rw [←hk']
    exact (Peanlib.Compare.mulAssoc _ _ _).symm.trans ((congrArg (fun z => z*ck) (Nat.mul_comm (k+1) ci)).trans (Peanlib.Compare.mulAssoc _ _ _))
  rw [gGeneral, gGeneral, hk0, hk1, subSame _ _ _ (ofNatNe hd), addNat i 1, subNatOfLE n i h, addNat]
  rw [quotientNat _ _ ci hiNZ hi, mulNat, quotientNat _ _ (ci*ck) hkNZ hprod]
  have hscalar : Int.sub (Int.mul (Int.ofNat (X*V)) (Int.sub (Int.ofNat (2*(i+1))) (Int.ofNat m)))
      (Int.mul (Int.ofNat (U*Y)) (Int.sub (Int.ofNat (2*i)) (Int.ofNat m))) = Int.ofNat (D*(ci*ck)) :=
    signedScalar m i (X*V) (U*Y) (D*(ci*ck)) law
  change divSigned (Int.sub (Int.mul (Int.ofNat (X*V)) (Int.sub (Int.ofNat (2*(i+1))) (Int.ofNat m)))
      (Int.mul (Int.ofNat (U*Y)) (Int.sub (Int.ofNat (2*i)) (Int.ofNat m)))) (Int.ofNat D) = rnat (ci*ck)
  rw [hscalar]
  have cross : divSigned (Int.ofNat (D*(ci*ck))) (Int.ofNat D) = divSigned (Int.ofNat (ci*ck)) (Int.ofNat 1) := by
    apply divEqCross cc (ofNatNe hd) (ofNatNe (fun e=>Nat.noConfusion e))
    change Int.ofNat ((D*(ci*ck))*1) = Int.ofNat ((ci*ck)*D)
    exact congrArg Int.ofNat ((Nat.mul_one _).trans (Nat.mul_comm _ _))
  exact cross.trans (divRepr (rnat (ci*ck)))
#print axioms gGeneral
#print axioms subNatOfLE
#print axioms quotientNat
#print axioms scaledDiff
#print axioms signedScalar
#print axioms exactStep
end Peanlib.GosperStepExact



