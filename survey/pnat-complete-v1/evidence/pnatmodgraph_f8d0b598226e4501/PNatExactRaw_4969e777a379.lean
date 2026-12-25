import GraphSupport
import Arithmetic
import PNatAuxSupport
import Mathlib.Data.PNat.Defs
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4969e777a379 : type_of% @PNat.mod_coe := by
  intro m k
  have certificate := Replay.arithmetic k.val (m.val%k.val) (m.val/k.val) (m.val/k.val).pred (k.modDivAux (m.val%k.val) (m.val/k.val)).1.val (k.modDivAux (m.val%k.val) (m.val/k.val)).2 (Peanlib.PNatAuxSupport.auxGraph k (m.val%k.val) (m.val/k.val))
  exact by
    split
    · rename_i h; exact (certificate.1 h).1
    · rename_i h; exact (certificate.2 h).1
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_4969e777a379
