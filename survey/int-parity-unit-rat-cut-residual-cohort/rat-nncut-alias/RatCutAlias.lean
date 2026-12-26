import NNRatExactNormalized_c9924e6ce940
import Mathlib.Data.NNRat.Defs
namespace Peanlib.RatCutAlias
open Peanlib.RatCoreBridge Peanlib.NNRatLiftSupport

theorem toNNRat_of_nonpos {q : Rat} (h : rle q rzero) : nnTo q=nnzero :=
  Peanlib.NNRatStructural.exact_c9924e6ce940.mpr h
end Peanlib.RatCutAlias
#print axioms Peanlib.RatCutAlias.toNNRat_of_nonpos
