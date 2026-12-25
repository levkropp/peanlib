import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_2c97d3550f79 : ∀ (n1 n2 : Nat) {d1 d2 : Nat}, Peanlib.RatProductBridge.nnmul Replay.arithmetic.1 (Peanlib.RatNormalizeBridge.nnDivNat n1 d1) (Peanlib.RatNormalizeBridge.nnDivNat n2 d2) = (Peanlib.RatNormalizeBridge.nnDivNat (n1*n2) (d1*d2)) := by
  intro n1 n2 d1 d2
  have certificate := Replay.arithmetic 
  exact by
    let a := (Peanlib.RatNormalizeBridge.nnDivNat n1 d1)
    let b := (Peanlib.RatNormalizeBridge.nnDivNat n2 d2)
    have mulE := Peanlib.RatProductBridge.nnProductNorm certificate.1 a b
    have znum (d : Nat) : Peanlib.RatNormalizeBridge.nnDivNat 0 d = Peanlib.RatCoreBridge.nnzero := by
      by_cases h : d=0
      · exact (congrArg (Peanlib.RatNormalizeBridge.nnDivNat 0) h).trans (Peanlib.RatNormalizeBridge.nnDivZero 0)
      · let u := Peanlib.RatNormalizeBridge.nnDivNat 0 d
        have e := Peanlib.RatNormalizeBridge.nnDivScale 0 d h
        have k := certificate.2.2.2 (Nat.gcd 0 d) (Peanlib.RatCoreBridge.nnnum u) (Peanlib.RatCoreBridge.nnden u) e.1 e.2.1 (Peanlib.RatCoreBridge.reducedRealize _ _ u.val.reduced)
        exact Peanlib.RatCoreBridge.nnZeroOfAbsDen k.1 k.2
    by_cases h1 : d1=0
    · have za : a=Peanlib.RatCoreBridge.nnzero := (congrArg (Peanlib.RatNormalizeBridge.nnDivNat n1) h1).trans (Peanlib.RatNormalizeBridge.nnDivZero n1)
      have e1 := congrArg Peanlib.RatCoreBridge.nnnum za
      have l := (congrArg (fun t => Peanlib.RatNormalizeBridge.nnDivNat t (Peanlib.RatCoreBridge.nnden a*Peanlib.RatCoreBridge.nnden b)) ((congrArg (fun t => t*Peanlib.RatCoreBridge.nnnum b) e1).trans (Nat.zero_mul _))).trans (znum _)
      have r := (congrArg (Peanlib.RatNormalizeBridge.nnDivNat (n1*n2)) ((congrArg (fun t => t*d2) h1).trans (Nat.zero_mul _))).trans (Peanlib.RatNormalizeBridge.nnDivZero (n1*n2))
      exact mulE.trans (l.trans r.symm)
    · by_cases h2 : d2=0
      · have zb : b=Peanlib.RatCoreBridge.nnzero := (congrArg (Peanlib.RatNormalizeBridge.nnDivNat n2) h2).trans (Peanlib.RatNormalizeBridge.nnDivZero n2)
        have e2 := congrArg Peanlib.RatCoreBridge.nnnum zb
        have l := (congrArg (fun t => Peanlib.RatNormalizeBridge.nnDivNat t (Peanlib.RatCoreBridge.nnden a*Peanlib.RatCoreBridge.nnden b)) ((congrArg (fun t => Peanlib.RatCoreBridge.nnnum a*t) e2).trans (Nat.mul_zero _))).trans (znum _)
        have r := (congrArg (Peanlib.RatNormalizeBridge.nnDivNat (n1*n2)) ((congrArg (fun t => d1*t) h2).trans (Nat.mul_zero _))).trans (Peanlib.RatNormalizeBridge.nnDivZero (n1*n2))
        exact mulE.trans (l.trans r.symm)
      · have ha := Peanlib.RatNormalizeBridge.nnDivScale n1 d1 h1
        have hb := Peanlib.RatNormalizeBridge.nnDivScale n2 d2 h2
        let u := Peanlib.RatCoreBridge.nnnum a*Peanlib.RatCoreBridge.nnnum b
        let v := Peanlib.RatCoreBridge.nnden a*Peanlib.RatCoreBridge.nnden b
        let x := Peanlib.RatNormalizeBridge.nnDivNat u v
        let y := (Peanlib.RatNormalizeBridge.nnDivNat (n1*n2) (d1*d2))
        have hv : v≠0 := Nat.ne_of_gt (Nat.mul_pos (Peanlib.RatCoreBridge.denPos a.val) (Peanlib.RatCoreBridge.denPos b.val))
        have hD : d1*d2≠0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h2))
        have hx := Peanlib.RatNormalizeBridge.nnDivScale u v hv
        have hy := Peanlib.RatNormalizeBridge.nnDivScale (n1*n2) (d1*d2) hD
        have cross := certificate.2.2.1 n1 n2 d1 d2 (Nat.gcd n1 d1) (Nat.gcd n2 d2) (Peanlib.RatCoreBridge.nnnum a) (Peanlib.RatCoreBridge.nnden a) (Peanlib.RatCoreBridge.nnnum b) (Peanlib.RatCoreBridge.nnden b) ha.2.1 ha.2.2 hb.2.1 hb.2.2
        have e := certificate.2.1 u v (n1*n2) (d1*d2) (Nat.gcd u v) (Nat.gcd (n1*n2) (d1*d2)) (Peanlib.RatCoreBridge.nnnum x) (Peanlib.RatCoreBridge.nnden x) (Peanlib.RatCoreBridge.nnnum y) (Peanlib.RatCoreBridge.nnden y) hx.1 hy.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2 (Peanlib.RatCoreBridge.reducedRealize _ _ x.val.reduced) (Peanlib.RatCoreBridge.reducedRealize _ _ y.val.reduced) (Peanlib.RatCoreBridge.denPos x.val) (Peanlib.RatCoreBridge.denPos y.val)
        exact mulE.trans (Peanlib.RatCoreBridge.nnFields (e.mp cross).1 (e.mp cross).2)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_2c97d3550f79
