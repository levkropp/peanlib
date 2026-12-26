import Replay
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import FinTupleInsertRev
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_097b5c443c20 : ∀ {n:Nat} {α:Sort u} (i:Fin (n+1)) (a:α) (f:Fin n→α) (j:Fin (n+1)), @Peanlib.FinTupleInsert.insertCF n (fun _=>α) i a f j.rev=@Peanlib.FinTupleInsert.insertCF n (fun _=>α) i.rev a (f∘Fin.rev) j := by
  intro n α i a f j
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleInsertRev.insertReverse certificate i a f j
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_097b5c443c20
