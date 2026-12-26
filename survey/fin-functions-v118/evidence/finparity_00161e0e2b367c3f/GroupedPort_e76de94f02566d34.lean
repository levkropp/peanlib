import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import NatCountPA
import FinDecision
import NatCountExtra
import ModListScalar
import NatModList
import FinTupleRepeat
import FinParityExact
import FinParitySignExact
import Mathlib.Data.Fin.Parity
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e76de94f0256 : ∀ {n:Nat} {R:Type u} [Monoid R] [HasDistribNeg R] (i:Fin (n+1)) (j:Fin n), (-1:R)^((Peanlib.FinParityExact.succAboveCF i j).val+(Peanlib.FinParityExact.predAboveCF j i).val) = -((-1:R)^(i.val+j.val)) := by
  intro n R inst instNeg i j
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParitySignExact.deletionSign certificate i j
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_e76de94f0256
