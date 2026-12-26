import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import FinXorGraph
import NatBinaryRecExact
import NatBoddRecExact
import Mathlib.Data.Nat.Bitwise
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_94aa7051f15e : ∀ {C:Nat→Sort u} (z:C 0) (f:∀ b n,C n→C (Nat.bit b n)) {n:Nat}, n≠0 → Peanlib.NatBinaryRecExact.binaryRecCF z f n=(Peanlib.NatBoddRecExact.boddRecon n ▸ f (Peanlib.BitView.cleanBodd n) (n/2) (Peanlib.NatBinaryRecExact.binaryRecCF z f (n/2))) := by
  intro C z f n h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBoddRecExact.recBoddNative certificate z f h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_94aa7051f15e
