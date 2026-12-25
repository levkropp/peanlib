import GraphSupport
import Arithmetic
import PNatAuxSupport
import Mathlib.Data.PNat.Basic
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_833009d07f6f : type_of% @PNat.modDivAux_spec := by
  intro k r q h
  have certificate := Replay.arithmetic k.val r q q.pred (k.modDivAux r q).1.val (k.modDivAux r q).2 (Peanlib.PNatAuxSupport.auxGraph k r q) (Peanlib.PNatAuxSupport.predGraph q) h
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_833009d07f6f
