import NNRatAdditionSupport
import NNRatLiftSupport

namespace Peanlib.NNRatSubSupport
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatAdditionBridge
open Peanlib.NNRatLiftSupport Peanis.Analysis.Difference
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem subCrossNat (cert : AddCert) (a b : NNQ) :
    let z := rsub cert a.val b.val
    (ipos z.num*nnden a)*nnden b + (nnnum b*nnden a)*z.den =
    (ineg z.num*nnden a)*nnden b + (nnnum a*nnden b)*z.den := by
  let z := rsub cert a.val b.val
  have hl : value ((ipos z.num*nnden a)*nnden b) ((ineg z.num*nnden a)*nnden b) =
      Int.mul (Int.mul z.num (Int.ofNat a.val.den)) (Int.ofNat b.val.den) :=
    (scale (nnden b) _ _).trans (congrArg (fun t => Int.mul t (Int.ofNat b.val.den))
      ((scale (nnden a) _ _).trans (congrArg (fun t => Int.mul t (Int.ofNat a.val.den)) (decode z.num))))
  have hr0 : value (nnnum a*nnden b) (nnnum b*nnden a) = rawSubNum a.val b.val := by
    unfold rawSubNum
    rw [←nnNumInt a,←nnNumInt b]
    change value (nnnum a*nnden b) (nnnum b*nnden a) = Int.add (Int.ofNat (nnnum a*nnden b)) (Int.negOfNat (nnnum b*nnden a))
    have e := Peanis.Analysis.Difference.add (nnnum a*nnden b) 0 0 (nnnum b*nnden a)
    rw [Nat.add_zero,Nat.zero_add,pos,negative] at e
    change value (nnnum a*nnden b) (nnnum b*nnden a) = Int.add (Int.ofNat (nnnum a*nnden b)) (Int.negOfNat (nnnum b*nnden a)) at e
    exact e
  have hr : value ((nnnum a*nnden b)*z.den) ((nnnum b*nnden a)*z.den) =
      Int.mul (rawSubNum a.val b.val) (Int.ofNat z.den) :=
    (scale z.den _ _).trans (congrArg (fun t => Int.mul t (Int.ofNat z.den)) hr0)
  exact (Peanis.Analysis.Difference.eq _ _ _ _).mp (hl.trans ((subCross cert a.val b.val).trans hr.symm))

abbrev LiftCert := ∀ n d : Nat, coprimeR n d →
    n*1+0*d ≤ 0*1+0*d → n=0 ∧ d=1

theorem liftRealize (cert : LiftCert) (q : NNQ) : nnTo q.val=q := by
  apply Subtype.ext
  change rmax q.val rzero=q.val
  unfold rmax
  split
  · rename_i h
    have e := cert (nnnum q) (nnden q) (reducedRealize (nnnum q) (nnden q) q.val.reduced) ((nnNonposRaw q).mp h)
    exact congrArg Subtype.val (nnZeroOfAbsDen e.1 e.2).symm
  · rfl
end Peanlib.NNRatSubSupport
#print axioms Peanlib.NNRatSubSupport.subCrossNat
#print axioms Peanlib.NNRatSubSupport.liftRealize



