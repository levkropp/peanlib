import GraphSupport
import Arithmetic
import PNatPrimeSupport
import Mathlib.Data.PNat.Prime
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_3152eea5cfd5 : ∀ {p : PNat} [h : Fact (Peanlib.PNatCompletePrime.MathlibView.prime p.val)], Fact (Peanlib.PNatCompletePrime.MathlibView.prime p.val) := by
  intro p h
  have certificate := Replay.arithmetic p.val
  exact by
    have a := (Peanlib.PNatCompletePrime.MathlibView.primeIff p.val).mpr h.out
    have g := certificate ⟨a.1,fun d hd h1 => (a.2 d ((Peanlib.Compare.dvdIff _ _).mp hd)).elim (fun e => False.elim (h1 e)) id⟩
    exact ⟨Peanlib.PNatCompletePrime.boundedPrimeRealize p.val ⟨g.1,fun d _ => g.2 d⟩⟩
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_3152eea5cfd5
