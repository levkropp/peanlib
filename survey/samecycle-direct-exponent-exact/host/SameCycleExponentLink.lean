-- Source-only proposal; ReplayExponent must be generated from the actual
-- verified exponent-pa-request receipt with exact prelude/namespace analysis.
import ModuloSupport
import ReplayExponent
open Peanlib.ScopeListSum Peanlib.FormPermModuloSupport
namespace Peanlib.SameCycleExponentLink

abbrev EC := ReplayExponent.exportedNegative
abbrev ExpComm := ∀ a b:Nat,a+b=b+a
abbrev ExpAssoc := ∀ a b c:Nat,(a+b)+c=a+(b+c)
abbrev ExpCancel := ∀ a b k:Nat,k+a=k+b→a=b
abbrev ExpGap := ∀ a b:Nat,NLe a b→NEx (fun k=>a+k=b)
abbrev ExpBundle := FEPair ExpComm (FEPair ExpAssoc (FEPair ExpCancel ExpGap))

-- Explicitly require the emitted PA interpretation to have exactly this
-- complete right-associated formula, not just a name match.
theorem bundleExact : ExpBundle := EC

theorem expCommPA (a b:Nat):a+b=b+a := by
  apply Decidable.byContradiction
  intro no
  exact bundleExact (fun law _=>no (law a b))

theorem expAssocPA (a b c:Nat):(a+b)+c=a+(b+c) := by
  apply Decidable.byContradiction
  intro no
  exact bundleExact (fun _ r=>r (fun law _=>no (law a b c)))

theorem expCancelPA (a b k:Nat)(h:k+a=k+b):a=b := by
  apply Decidable.byContradiction
  intro no
  exact bundleExact (fun _ r=>r (fun _ r=>r (fun law _=>no (law a b k h))))

theorem expGapPA {a b:Nat}(h:a≤b) : NEx (fun k=>a+k=b) := by
  intro no
  exact bundleExact (fun _ r=>r (fun _ r=>r (fun _ law=>law a b ((nLeIff _ _).mpr h) no)))

-- Canonical signed witness gap, using actual PA ordered gap witness and
-- independent checked finite-index cancellation interpretation. No witness of
-- any arbitrary native carrier is chosen by classical choice.
theorem canonicalGapDirectPA {a b:Nat}(h:b≤a):b+(a-b)=a := by
  apply Decidable.byContradiction
  intro no
  exact expGapPA h (fun k e=>
    let hk:a-b=k:=(congrArg (·-b) e.symm).trans (feUndoPA (fmBase ReplayModulo.exportedNegative) b k)
    no ((congrArg (b+·) hk).trans e))

end Peanlib.SameCycleExponentLink
