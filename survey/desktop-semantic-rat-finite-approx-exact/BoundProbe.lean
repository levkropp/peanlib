import GapProbe
import RatApproxArithmetic
import RatSignedEncoding
import Lean.Util.CollectAxioms
namespace RatApproxBound
open Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatAdditionBridge Peanlib.RatPowerSupport Peanlib.RatOrderBridge Peanlib.RatSignedNormalizeBridge Peanlib.SignedEncoding
open RatFiniteGap
def subCode (a b : Rat) : Code :=
  rawAdd (scaleRaw (encode a.num) b.den) (rawNeg (scaleRaw (encode b.num) a.den))
theorem subDecode (a b : Rat) : decode (subCode a b) = rawSubNum a b := by
  let A := scaleRaw (encode a.num) b.den
  let B := scaleRaw (encode b.num) a.den
  have l : decode A = Int.mul a.num (Int.ofNat b.den) :=
    (scaleRaw_correct (encode a.num) b.den).trans (congrArg (fun z => Int.mul z (Int.ofNat b.den)) (decode_encode a.num))
  have r : decode (rawNeg B) = Int.neg (Int.mul b.num (Int.ofNat a.den)) :=
    (rawNeg_correct B).trans (congrArg Int.neg ((scaleRaw_correct (encode b.num) a.den).trans
      (congrArg (fun z => Int.mul z (Int.ofNat a.den)) (decode_encode b.num))))
  exact (rawAdd_correct A (rawNeg B)).trans
    ((congrArg (fun z => Int.add z (decode (rawNeg B))) l).trans
      (congrArg (Int.add (Int.mul a.num (Int.ofNat b.den))) r))
theorem diffCases (p n : Nat) :
    p+(decode ⟨p,n⟩).natAbs=n ∨ n+(decode ⟨p,n⟩).natAbs=p := by
  cases Nat.decLe p n with
  | isTrue h =>
    left
    have C : Eqv ⟨p,n⟩ ⟨0,n-p⟩ := by
      change p+(n-p)=n+0
      exact (Peanlib.Compare.addSub h).trans (Nat.add_zero n).symm
    have D := congrArg Int.natAbs ((eqv_iff _ _).mp C)
    have E : (decode ⟨0,n-p⟩).natAbs=n-p :=
      (natAbs_correct ⟨0,n-p⟩ (Nat.zero_mul _)).trans (Nat.zero_add _)
    rw [D,E]
    exact Peanlib.Compare.addSub h
  | isFalse h =>
    right
    have hh := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have C : Eqv ⟨p,n⟩ ⟨p-n,0⟩ := by
      change p+0=n+(p-n)
      exact (Nat.add_zero p).trans (Peanlib.Compare.addSub hh).symm
    have D := congrArg Int.natAbs ((eqv_iff _ _).mp C)
    have E : (decode ⟨p-n,0⟩).natAbs=p-n :=
      (natAbs_correct ⟨p-n,0⟩ (Nat.mul_zero _)).trans (Nat.add_zero _)
    rw [D,E]
    exact Peanlib.Compare.addSub hh
theorem gapCases (a b : Rat) :
    a.num.natAbs*b.den+(rawSubNum a b).natAbs=b.num.natAbs*a.den ∨
    b.num.natAbs*a.den+(rawSubNum a b).natAbs=a.num.natAbs*b.den ∨
    (rawSubNum a b).natAbs=a.num.natAbs*b.den+b.num.natAbs*a.den := by
  have E := congrArg Int.natAbs (subDecode a b)
  cases ha : a.num with
  | ofNat A =>
    cases hb : b.num with
    | ofNat B =>
      unfold subCode at E
      rw [ha,hb] at E
      change (decode ⟨A*b.den+0*a.den,0*b.den+B*a.den⟩).natAbs=(rawSubNum a b).natAbs at E
      rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add] at E
      change A*b.den+_ = B*a.den ∨ B*a.den+_ = A*b.den ∨ _ = A*b.den+B*a.den
      rw [← E]
      exact (diffCases (A*b.den) (B*a.den)).elim Or.inl (fun h => Or.inr (Or.inl h))
    | negSucc B =>
      unfold subCode at E
      rw [ha,hb] at E
      change (decode ⟨A*b.den+(B+1)*a.den,0*b.den+0*a.den⟩).natAbs=(rawSubNum a b).natAbs at E
      rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add] at E
      change A*b.den+_ = (B+1)*a.den ∨ (B+1)*a.den+_ = A*b.den ∨ _ = A*b.den+(B+1)*a.den
      right;right
      exact E.symm.trans ((natAbs_correct ⟨A*b.den+(B+1)*a.den,0⟩ (Nat.mul_zero _)).trans (Nat.add_zero _))
  | negSucc A =>
    cases hb : b.num with
    | ofNat B =>
      unfold subCode at E
      rw [ha,hb] at E
      change (decode ⟨0*b.den+0*a.den,(A+1)*b.den+B*a.den⟩).natAbs=(rawSubNum a b).natAbs at E
      rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add] at E
      change (A+1)*b.den+_ = B*a.den ∨ B*a.den+_ = (A+1)*b.den ∨ _ = (A+1)*b.den+B*a.den
      right;right
      exact E.symm.trans ((natAbs_correct ⟨0,(A+1)*b.den+B*a.den⟩ (Nat.zero_mul _)).trans (Nat.zero_add _))
    | negSucc B =>
      unfold subCode at E
      rw [ha,hb] at E
      change (decode ⟨0*b.den+(B+1)*a.den,(A+1)*b.den+0*a.den⟩).natAbs=(rawSubNum a b).natAbs at E
      rw [Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.add_zero] at E
      change (A+1)*b.den+_ = (B+1)*a.den ∨ (B+1)*a.den+_ = (A+1)*b.den ∨ _ = (A+1)*b.den+(B+1)*a.den
      rw [← E]
      exact (diffCases ((B+1)*a.den) ((A+1)*b.den)).elim (fun h => Or.inr (Or.inl h)) Or.inl

theorem fixedBound (ac : AddCert) (pc : ProductCert) (pw : PowCert) (a b : Rat) (h : cleanPred ac pc pw a b) :
    b.num.natAbs+b.den ≤ a.num.natAbs+a.den := by
  have G := (cleanGap ac pc pw a b).mp h
  have H := RatApproxReplay.arithmetic a.num.natAbs a.den b.num.natAbs b.den (rawSubNum a b).natAbs
    (denPos a) (denPos b) (reducedRealize _ _ a.reduced) (reducedRealize _ _ b.reduced) G
  exact (gapCases a b).elim H.1 (fun s => s.elim H.2.1 H.2.2)
#print axioms subDecode
#print axioms diffCases
#print axioms gapCases
#print axioms fixedBound
end RatApproxBound

