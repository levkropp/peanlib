import NNRatExactNormalized_c1ed4cc9a2c9
import Mathlib.Data.Rat.Defs
namespace Peanlib.RatDefsExtra
open Peanlib.RatCoreBridge

theorem intCast_inj {a b : Int} : rint a=rint b ↔ a=b :=
  ⟨Peanlib.NNRatStructural.exact_c1ed4cc9a2c9,congrArg rint⟩
end Peanlib.RatDefsExtra
#print axioms Peanlib.RatDefsExtra.intCast_inj
