import Replay
import FinTableBase
import FinTableSupport
import FinTupleIndex
import FinTupleCons
import FinTupleAntiExact
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_59681f82be71 : ∀ (k n:Nat), (Peanlib.FinTupleAntiExact.antiCF k n).Nodup := by
  intro k n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleAntiExact.antiNodup certificate k n

theorem exact_acd66ec75426 : ∀ (k n:Nat), (Peanlib.FinTupleAntiExact.antiCF k n).Nodup := by
  intro k n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleAntiExact.antiNodup certificate k n

theorem exact_efdef7dfebf7 : ∀ (k n:Nat), (Peanlib.FinTupleAntiExact.antiCF k n).Pairwise (Pi.Lex (·<·) (fun {_} => (·<·))) := by
  intro k n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleAntiExact.antiLex certificate k n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_59681f82be71
#print axioms Peanlib.FinFunctionExact.exact_acd66ec75426
#print axioms Peanlib.FinFunctionExact.exact_efdef7dfebf7
