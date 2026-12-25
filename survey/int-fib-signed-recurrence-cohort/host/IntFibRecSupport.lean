import IntFibSupport
import AbsDvdSupport
import SignedBoddPort_de20b5d64ca96707
import SignedBoddPort_89db5769f79d04b3
import ParityReplay_b08834f2b77d044a
namespace Peanlib.IntFibRec
open Peanlib.IntFib Peanlib.ENatPowCompare Peanlib.SignedBits
def negCFIte (z:Int) : Int :=
  @ite Int (Even z) (cleanDecEven z) (-iFib z) (iFib z)
theorem evenBoddCF (z:Int) : Even z↔ibodd z=false := by
  have h: Int.ofNat (ibodd z).toNat=z%2 := signedBoddRemCF Replay_parity_auto_b08834f2b77d044a.exportedNegative z
  constructor
  · intro e
    have q: Int.ofNat (ibodd z).toNat=0:=h.trans ((evenIffCF _).mp e)
    cases hd:ibodd z with
    | false=>rfl
    | true=>rw [hd] at q;cases q
  · intro e
    exact (evenIffCF _).mpr (h.symm.trans (congrArg (fun b:Bool=>Int.ofNat b.toNat) e))
theorem evenNegCF (z:Int) : Even (-z)↔Even z :=
  (evenBoddCF _).trans ((iff_of_eq (congrArg (fun b:Bool=>b=false) (sbodd_auto_int_bodd_neg z))).trans (evenBoddCF _).symm)
theorem evenNextCF (z:Int) : Even (z+1)↔¬Even z := by
  have h:ibodd (z+1)=xor (ibodd z) true := (sbodd_auto_int_bodd_add z 1).trans (congrArg (xor (ibodd z)) (show ibodd 1=true from rfl))
  constructor
  · intro he e
    have e0:ibodd z=false:=(evenBoddCF _).mp e
    have e1:ibodd (z+1)=false:=(evenBoddCF _).mp he
    rw [e0] at h
    exact Bool.noConfusion (h.symm.trans e1)
  · intro no
    have e1:ibodd z=true:=by
      cases hd:ibodd z with
      | false=>exact False.elim (no ((evenBoddCF _).mpr hd))
      | true=>rfl
    exact (evenBoddCF _).mpr (h.trans (congrArg (fun b:Bool=>xor b true) e1))
theorem negSuccFibCF (n:Nat) : iFib (Int.negSucc n)=
  @ite Int (Even (Int.negSucc n)) (cleanDecEven (Int.negSucc n)) (-(fibNat n.succ:Int)) (fibNat n.succ:Int) := by
  unfold iFib
  rw [if_neg (negSuccNonnegFalse n)]
  rfl
theorem signedNegCF (H:FibTotalCert) (z:Int) : iFib (-z)=negCFIte z := by
  cases z with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ n=>
      change iFib (Int.negSucc n)=negCFIte (Int.ofNat n.succ)
      rw [negSuccFibCF]
      unfold negCFIte
      rw [show iFib (Int.ofNat n.succ)=(fibNat n.succ:Int) from iFibOfNatCF H _]
      cases h:(cleanDecEven (Int.ofNat n.succ)) with
      | isTrue hE=>rw [if_pos hE,if_pos (show Even (Int.negSucc n) from (evenNegCF (Int.ofNat n.succ)).mpr hE)]
      | isFalse hE=>rw [if_neg hE,if_neg (show ¬Even (Int.negSucc n) from fun h=>hE ((evenNegCF (Int.ofNat n.succ)).mp h))]
  | negSucc n=>
    change iFib (Int.ofNat n.succ)=negCFIte (Int.negSucc n)
    unfold negCFIte
    rw [show iFib (Int.ofNat n.succ)=(fibNat n.succ:Int) from iFibOfNatCF H _,negSuccFibCF]
    cases h:cleanDecEven (Int.negSucc n) with
    | isTrue hE=>
      rw [if_pos hE,if_pos hE]
      generalize e:fibNat n.succ=v
      cases v <;> rfl
    | isFalse hE=>rw [if_neg hE,if_neg hE]

open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem natFibStepCF (H:∀ n x y z:Nat,nFib n x→nFib n.succ y→nFib n.succ.succ z→z=x+y) (n:Nat) : fibNat n.succ.succ=fibNat n+fibNat n.succ := H n _ _ _ (fibReal n) (fibReal n.succ) (fibReal n.succ.succ)
def FibStepCert : Prop := ∀ n x y z:Nat,nFib n x→nFib n.succ y→nFib n.succ.succ z→z=x+y
theorem natDiffSumCF (a b:Nat) : Int.ofNat (a+b)+(-Int.ofNat b)=Int.ofNat a := by
  let A:=natCode (a+b);let B:=rawNeg (natCode b);let C:=natCode a
  have hh:Eqv (rawAdd A B) C := by
    change ((a+b)+0)+0=(0+b)+a
    simpa only [Nat.add_zero,Nat.zero_add] using Nat.add_comm a b
  exact (add_correct A B (natCode_correct _) (neg_correct _ (natCode_correct _))).symm.trans (((eqv_iff _ _).mp hh).trans (natCode_correct _))
theorem negNatDiffSumCF (a b:Nat) : -Int.ofNat (a+b)+Int.ofNat b=-Int.ofNat a := by
  let A:=rawNeg (natCode (a+b));let B:=natCode b;let C:=rawNeg (natCode a)
  have hh:Eqv (rawAdd A B) C := by
    change (0+b)+a=((a+b)+0)+0
    simpa only [Nat.add_zero,Nat.zero_add] using Nat.add_comm b a
  exact (add_correct A B (neg_correct _ (natCode_correct _)) (natCode_correct _)).symm.trans (((eqv_iff _ _).mp hh).trans (neg_correct _ (natCode_correct _)))
theorem negSuccAddOneCF (n:Nat) : Int.negSucc n.succ+1=Int.negSucc n := by
  change Int.subNatNat 1 n.succ.succ=Int.negSucc n
  rfl
theorem negSuccAddTwoCF (n:Nat) : Int.negSucc n.succ.succ+2=Int.negSucc n := by
  change Int.subNatNat 2 n.succ.succ.succ=Int.negSucc n
  rfl
theorem fibStepSignedCF (H:FibStepCert) (x:Int) : iFib (x+2)=iFib x+iFib (x+1) := by
  cases x with
  | ofNat n=>
    change Int.ofNat (fibNat n.succ.succ)=Int.ofNat (fibNat n+fibNat n.succ)
    exact congrArg Int.ofNat (natFibStepCF H n)
  | negSucc n=>
    cases n with
    | zero=>rfl
    | succ n=>
      cases n with
      | zero=>rfl
      | succ n=>
        rw [negSuccAddOneCF,negSuccAddTwoCF]
        have h1 : Even (Int.negSucc n.succ) ↔ ¬Even (Int.negSucc n.succ.succ) := by
          have h:=evenNextCF (Int.negSucc n.succ.succ)
          rw [negSuccAddOneCF] at h
          exact h
        have h2 : Even (Int.negSucc n) ↔ ¬Even (Int.negSucc n.succ) := by
          have h:=evenNextCF (Int.negSucc n.succ)
          rw [negSuccAddOneCF] at h
          exact h
        rw [negSuccFibCF,negSuccFibCF,negSuccFibCF]
        cases hd:cleanDecEven (Int.negSucc n.succ.succ) with
        | isTrue he=>
          have hn:¬Even (Int.negSucc n.succ):=fun hh=>h1.mp hh he
          have he2:Even (Int.negSucc n):=h2.mpr hn
          rw [if_pos he,if_neg hn,if_pos he2,natFibStepCF H n.succ]
          exact (negNatDiffSumCF _ _).symm
        | isFalse hn=>
          have he:Even (Int.negSucc n.succ):=h1.mpr hn
          have hn2:¬Even (Int.negSucc n):=fun hh=>h2.mp hh he
          rw [if_neg hn,if_pos he,if_neg hn2,natFibStepCF H n.succ]
          exact (natDiffSumCF _ _).symm

theorem signedSubSumRightCF (a b:Int) : (a+b)-b=a := by
  let A:=encode a;let B:=encode b
  have hh:Eqv (rawAdd (rawAdd A B) (rawNeg B)) A := by
    change ((A.pos+B.pos)+B.neg)+A.neg=((A.neg+B.neg)+B.pos)+A.pos
    rw [Nat.add_assoc A.pos B.pos B.neg,Nat.add_assoc A.neg B.neg B.pos,Nat.add_comm B.neg B.pos]
    exact (Nat.add_right_comm A.pos (B.pos+B.neg) A.neg).trans ((congrArg (fun t=>t+(B.pos+B.neg)) (Nat.add_comm A.pos A.neg)).trans (Nat.add_right_comm A.neg (B.pos+B.neg) A.pos).symm)
  exact (add_correct (rawAdd A B) (rawNeg B) (add_correct _ _ (decode_encode _) (decode_encode _)) (neg_correct _ (decode_encode _))).symm.trans (((eqv_iff _ _).mp hh).trans (decode_encode _))
theorem signedSubSumLeftCF (a b:Int) : (a+b)-a=b :=
  (congrArg (fun z:Int=>z-a) (intAddCommCF a b)).trans (signedSubSumRightCF b a)
theorem fibStepSubRightCF (H:FibStepCert) (x:Int) : iFib x=iFib (x+2)-iFib (x+1) :=
  ((congrArg (fun z:Int=>z-iFib (x+1)) (fibStepSignedCF H x)).trans (signedSubSumRightCF _ _)).symm
theorem fibStepSubLeftCF (H:FibStepCert) (x:Int) : iFib (x+1)=iFib (x+2)-iFib x :=
  ((congrArg (fun z:Int=>z-iFib x) (fibStepSignedCF H x)).trans (signedSubSumLeftCF _ _)).symm

theorem fibNegNatPowCF (H:FibTotalCert) (n:Nat) : iFib (-(n:Int))=Int.pow (-1) (n+1)*(fibNat n:Int) := by
  rw [signedNegCF H]
  unfold negCFIte
  rw [iFibOfNatCF H]
  have he : Even (Int.ofNat n+1) ↔ ((n+1)%2=0) :=
    (evenIffCF _).trans ⟨fun e=>Int.ofNat.inj e,fun e=>congrArg Int.ofNat e⟩
  have hnext := evenNextCF (Int.ofNat n)
  change (@ite Int (Even (n:Int)) (cleanDecEven (n:Int)) (-(fibNat n:Int)) (fibNat n:Int)) =
    (if (n+1)%2=0 then Int.ofNat (Nat.pow 1 (n+1)) else Int.negOfNat (Nat.pow 1 (n+1)))*(fibNat n:Int)
  rw [show Nat.pow 1 (n+1)=1 from Nat.one_pow _]
  cases hd:cleanDecEven (n:Int) with
  | isTrue hE=>
    have hn:¬(n+1)%2=0:=fun g=>hnext.mp (he.mpr g) hE
    rw [if_pos hE,if_neg hn]
    change -(fibNat n:Int)=(-1:Int)*Int.ofNat (fibNat n)
    change Int.negOfNat (fibNat n)=Int.negOfNat (1*fibNat n)
    rw [Nat.one_mul]
  | isFalse hE=>
    have hp:(n+1)%2=0:=he.mp (hnext.mpr hE)
    rw [if_neg hE,if_pos hp]
    change Int.ofNat (fibNat n)=Int.ofNat (1*fibNat n)
    rw [Nat.one_mul]

def GcdG (a b g:Nat) := nPair (nDvd g a) (nPair (nDvd g b) (∀ d,nDvd d a→nDvd d b→nDvd d g))
def FibGcdCert : Prop := ∀ a b g z x y h:Nat,GcdG a b g→nFib g z→nFib a x→nFib b y→GcdG x y h→z=h
theorem natFibGcdCF (H:FibGcdCert) (a b:Nat) : fibNat (Nat.gcd a b)=Nat.gcd (fibNat a) (fibNat b) :=
  H a b _ _ _ _ _ ((nGcdIff _ _ _).mpr rfl) (fibReal _) (fibReal _) (fibReal _) ((nGcdIff _ _ _).mpr rfl)
theorem fibAbsCF (z:Int) : (iFib z).natAbs=fibNat z.natAbs := by
  cases z with
  | ofNat n=>rfl
  | negSucc n=>
    rw [negSuccFibCF]
    cases h:cleanDecEven (Int.negSucc n) with
    | isTrue hE=>
      rw [if_pos hE]
      exact Peanlib.SignedMagnitude.natAbsNegOfNatCF (fibNat n.succ)
    | isFalse hE=>rw [if_neg hE];rfl
theorem fibGcdSignedCF (H:FibGcdCert) (a b:Int) : Int.gcd (iFib a) (iFib b)=fibNat (Int.gcd a b) := by
  change Nat.gcd (iFib a).natAbs (iFib b).natAbs=fibNat (Nat.gcd a.natAbs b.natAbs)
  rw [fibAbsCF,fibAbsCF]
  exact (natFibGcdCF H _ _).symm

theorem absDvdForwardCF {a b:Int} (h:a∣b) : a.natAbs∣b.natAbs := by
  obtain ⟨k,h⟩:=h
  exact ⟨k.natAbs,(congrArg Int.natAbs h).trans (Peanlib.SignedMagnitude.natAbsMulCF _ _)⟩
theorem absDvdBackwardCF {a b:Int} (h:a.natAbs∣b.natAbs) : a∣b := by
  cases a with
  | ofNat a=>
    cases b with
    | ofNat b=>
      obtain ⟨k,h⟩:=h
      exact ⟨Int.ofNat k,congrArg Int.ofNat h⟩
    | negSucc b=>
      obtain ⟨k,h⟩:=h
      change b.succ=a*k at h
      refine ⟨-Int.ofNat k,?_⟩
      cases k with
      | zero=>cases h
      | succ k=>exact congrArg Int.negOfNat h
  | negSucc a=>
    cases b with
    | ofNat b=>
      obtain ⟨k,h⟩:=h
      change b=a.succ*k at h
      refine ⟨-Int.ofNat k,?_⟩
      cases k with
      | zero=>subst b;rfl
      | succ k=>exact congrArg Int.ofNat h
    | negSucc b=>
      obtain ⟨k,h⟩:=h
      change b.succ=a.succ*k at h
      exact ⟨Int.ofNat k,congrArg Int.negOfNat h⟩
theorem fibDvdSignedCF (H:FibGcdCert) (a b:Int) (h:a∣b) : iFib a∣iFib b := by
  apply absDvdBackwardCF
  rw [fibAbsCF,fibAbsCF]
  have hab:=absDvdForwardCF h
  have ga:Nat.gcd a.natAbs b.natAbs=a.natAbs := by
    apply Eq.symm
    apply (greatestIff _ _ _).mp
    exact ⟨⟨1,Nat.mul_one _ |>.symm⟩,hab,fun d e _=>e⟩
  have F:=natFibGcdCF H a.natAbs b.natAbs
  rw [ga] at F
  exact F.symm ▸ (gcdGreatest (fibNat a.natAbs) (fibNat b.natAbs)).2.1
end Peanlib.IntFibRec
#print axioms Peanlib.IntFibRec.evenBoddCF
#print axioms Peanlib.IntFibRec.evenNegCF
#print axioms Peanlib.IntFibRec.evenNextCF
#print axioms Peanlib.IntFibRec.signedNegCF

#print axioms Peanlib.IntFibRec.natDiffSumCF
#print axioms Peanlib.IntFibRec.negNatDiffSumCF
#print axioms Peanlib.IntFibRec.fibStepSignedCF

#print axioms Peanlib.IntFibRec.signedSubSumRightCF
#print axioms Peanlib.IntFibRec.fibStepSubRightCF
#print axioms Peanlib.IntFibRec.fibStepSubLeftCF

#print axioms Peanlib.IntFibRec.fibNegNatPowCF

#print axioms Peanlib.IntFibRec.natFibGcdCF
#print axioms Peanlib.IntFibRec.fibAbsCF
#print axioms Peanlib.IntFibRec.fibGcdSignedCF

#print axioms Peanlib.IntFibRec.absDvdForwardCF
#print axioms Peanlib.IntFibRec.absDvdBackwardCF
#print axioms Peanlib.IntFibRec.fibDvdSignedCF
