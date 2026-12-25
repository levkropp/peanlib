import GraphSupport
import Arithmetic
import Mathlib.Data.Nat.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_71a50d448ce3 : type_of% @Fin.coe_covBy_iff := by
  intro n a b
  have certificate := Replay.arithmetic n a.val b.val b.isLt
  exact Iff.intro (fun h => let e := certificate.mp h; ⟨e.1,fun c => e.2 c.val c.isLt⟩) (fun h => certificate.mpr ⟨h.1,fun c hc => h.2 (c:=⟨c,hc⟩)⟩)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_71a50d448ce3
