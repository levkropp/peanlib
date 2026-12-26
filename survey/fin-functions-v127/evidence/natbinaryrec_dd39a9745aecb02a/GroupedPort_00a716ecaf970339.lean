import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import FinXorGraph
import NatBinaryRecExact
import NatBoddRecExact
import Mathlib.Data.Nat.Bits
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_806732209cbd : ∀ {motive:Nat→Sort u} (H:∀ b n,motive (Nat.bit b n)) (n:Nat), Peanlib.NatBinaryRecExact.bitCasesCF (2*n) H=H false n := by
  intro motive H n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBinaryRecExact.casesBit certificate H false n

theorem exact_2aeb0fa24287 : ∀ {motive:Nat→Sort u} (H:∀ b n,motive (Nat.bit b n)) (n:Nat), Peanlib.NatBinaryRecExact.bitCasesCF (2*n+1) H=H true n := by
  intro motive H n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBinaryRecExact.casesBit certificate H true n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_806732209cbd
#print axioms Peanlib.FinFunctionExact.exact_2aeb0fa24287
