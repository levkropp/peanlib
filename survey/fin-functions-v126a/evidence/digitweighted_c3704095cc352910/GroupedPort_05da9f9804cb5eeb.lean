import Replay
import FinTableBase
import FinTableSupport
import NatDigitWeightedExact
import Mathlib.Data.Nat.Digits.Lemmas
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_b5f8287ae7cc : ∀ (b:Nat) (l:List Nat), Peanlib.NatDigitWeightedExact.sumCF (l.zipWith (fun a i:Nat=>a*Nat.pow b (i+1)) (List.range l.length))=b*Peanlib.NatDigitWeightedExact.sumCF (l.zipWith (fun a i:Nat=>a*Nat.pow b i) (List.range l.length)) := by
  intro b l
  have certificate := Replay.exportedNegative
  exact Peanlib.NatDigitWeightedExact.zipWeighted certificate b l

theorem exact_e5ace75ebc93 : ∀ (b:Nat) (l:List Nat), Peanlib.NatDigitWeightedExact.hornerCF b l=Peanlib.NatDigitWeightedExact.sumCF (List.mapIdx (fun i a=>a*Nat.pow b i) l) := by
  intro b l
  have certificate := Replay.exportedNegative
  exact Peanlib.NatDigitWeightedExact.ofDigitsWeighted certificate b l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_b5f8287ae7cc
#print axioms Peanlib.FinFunctionExact.exact_e5ace75ebc93
