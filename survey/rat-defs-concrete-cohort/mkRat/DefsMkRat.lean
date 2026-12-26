import Arithmetic
import RatSquareSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.RatDefsExtra
open Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSquareSupport
set_option linter.deprecated false
set_option linter.auxLemma false

-- Product of a reduced fraction with 1 uses the PA cross-reduction certificate:
-- no extra factor appears in either coordinate, and the product is its
-- normalization at the unscaled original numerator and denominator.
theorem mkRat_self (q : Rat) : normSigned q.num q.den=q := by
  let pc := Replay.arithmetic.1
  let one := rint 1
  have f := productFields pc q one (gcdOne q.num.natAbs) (coprimeSwap (gcdOne q.den))
  have e : rmul pc q one=q :=
    ratFields (f.1.trans (intMulOne q.num)) (f.2.trans (Nat.mul_one q.den))
  have h : rmul pc q one=normSigned q.num q.den :=
    (productNorm pc q one).trans (congrArg₂ normSigned (intMulOne q.num) (Nat.mul_one q.den))
  exact h.symm.trans e
end Peanlib.RatDefsExtra
#print axioms Peanlib.RatDefsExtra.mkRat_self
