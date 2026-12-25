import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_ad8a49eaf085 : ∀ {p q : Peanlib.RatCoreBridge.NNQ}, p.val≠q.val ↔ p≠q := by
  intro p q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum p) (Peanlib.RatCoreBridge.nnden p) (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q)
  exact Iff.intro (fun h e => h ((fun h => let v := certificate.mpr ⟨congrArg Peanlib.RatCoreBridge.nnnum h,congrArg Peanlib.RatCoreBridge.nnden h⟩; Peanlib.RatCoreBridge.ratFields ((Peanlib.RatCoreBridge.nnNumInt p).symm.trans ((congrArg Int.ofNat v.1).trans (Peanlib.RatCoreBridge.nnNumInt q))) v.2) e)) (fun h e => h ((fun h => let v := certificate.mp ⟨congrArg (fun r : Rat => r.num.natAbs) h,congrArg Rat.den h⟩; Peanlib.RatCoreBridge.nnFields v.1 v.2) e))
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_ad8a49eaf085
