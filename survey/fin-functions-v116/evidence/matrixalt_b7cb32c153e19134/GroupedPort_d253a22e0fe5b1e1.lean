import Replay
import FinTableBase
import FinTableSupport
import ModListScalar
import NatModList
import FinTupleIndex
import FinTupleCons
import MatrixAltExact
import Mathlib.Data.Fin.VecNotation
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_dcc3d3445ad7 : ∀ {α:Type u} {n:Nat} (x:α) (u:Fin n→α) (i:Fin (n+1)), @Peanlib.FinTupleCons.consCF n (fun _=>α) x u (Fin.add i i)=Peanlib.MatrixAltExact.alt0CF rfl (Peanlib.MatrixAltExact.vecAppendCF rfl (@Peanlib.FinTupleCons.consCF n (fun _=>α) x u) (@Peanlib.FinTupleCons.consCF n (fun _=>α) x u)) i := by
  intro α n x u i
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixAltExact.consBit0 certificate x u i

theorem exact_a36bdc71b55b : ∀ {α:Type u} {n:Nat} (x:α) (u:Fin n→α) (i:Fin (n+1)), @Peanlib.FinTupleCons.consCF n (fun _=>α) x u (Fin.add (Fin.add i i) (Peanlib.MatrixAltExact.oneCF n))=Peanlib.MatrixAltExact.alt1CF rfl (Peanlib.MatrixAltExact.vecAppendCF rfl (@Peanlib.FinTupleCons.consCF n (fun _=>α) x u) (@Peanlib.FinTupleCons.consCF n (fun _=>α) x u)) i := by
  intro α n x u i
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixAltExact.consBit1 certificate x u i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_dcc3d3445ad7
#print axioms Peanlib.FinFunctionExact.exact_a36bdc71b55b
