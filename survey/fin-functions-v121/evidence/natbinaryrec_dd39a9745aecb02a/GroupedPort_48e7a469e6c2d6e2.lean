import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import FinXorGraph
import NatBinaryRecExact
import Mathlib.Data.Nat.BinaryRec
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8572ec19302a : ∀ {motive:Nat→Sort u} (step:∀ b n,motive (Nat.bit b n)) (b:Bool) (n:Nat), Peanlib.NatBinaryRecExact.bitCasesCF (Nat.bit b n) step=step b n := by
  intro motive step b n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBinaryRecExact.casesBit certificate step b n

theorem exact_222300eae329 : ∀ {motive:Nat→Sort u} {zero:motive 0} {step:∀ (b:Bool) (n:Nat), motive n→motive (Nat.bit b n)} (b:Bool) (n:Nat), step false 0 zero=zero∨(n=0→b=true) → Peanlib.NatBinaryRecExact.binaryRecCF zero step (Nat.bit b n)=step b n (Peanlib.NatBinaryRecExact.binaryRecCF zero step n) := by
  intro motive zero step b n h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBinaryRecExact.recEq certificate zero step b n h

theorem exact_fb200df969ff : ∀ {motive:Nat→Sort u} (zero:motive 0) (step:∀ (b:Bool) (n:Nat), motive n→motive (Nat.bit b n)), Peanlib.NatBinaryRecExact.binaryRecCF zero step 1=step true 0 zero := by
  intro motive zero step
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBinaryRecExact.recOne certificate zero step

theorem exact_b211c123818f : ∀ {motive:Nat→Sort u} {zero:motive 0} {step:∀ (b:Bool) (n:Nat), (n=0→b=true)→motive n→motive (Nat.bit b n)} (b:Bool) (n:Nat) (h:n=0→b=true), Peanlib.NatBinaryRecExact.binaryRecPrimeCF zero step (Nat.bit b n)=step b n h (Peanlib.NatBinaryRecExact.binaryRecPrimeCF zero step n) := by
  intro motive zero step b n h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBinaryRecExact.recPrimeEq certificate zero step b n h

theorem exact_4d0ffbb67351 : ∀ {motive:Nat→Sort u} (zero:motive 0) (step:∀ (b:Bool) (n:Nat), (n=0→b=true)→motive n→motive (Nat.bit b n)), Peanlib.NatBinaryRecExact.binaryRecPrimeCF zero step 1=step true 0 (fun _=>rfl) zero := by
  intro motive zero step
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBinaryRecExact.recPrimeOne certificate zero step

theorem exact_8436ff993d51 : ∀ {motive:Nat→Sort u} {zero:motive 0} {one:motive 1} {step:∀ (b:Bool) (n:Nat), n≠0→motive n→motive (Nat.bit b n)} (b:Bool) (n:Nat) (h:n≠0), Peanlib.NatBinaryRecExact.binaryRecOneCF zero one step (Nat.bit b n)=step b n h (Peanlib.NatBinaryRecExact.binaryRecOneCF zero one step n) := by
  intro motive zero one step b n h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBinaryRecExact.recFromOneEq certificate zero one step b n h

theorem exact_fe754b8c28e9 : ∀ {motive:Nat→Sort u} {zero:motive 0} {one:motive 1} (step:∀ (b:Bool) (n:Nat), n≠0→motive n→motive (Nat.bit b n)), Peanlib.NatBinaryRecExact.binaryRecOneCF zero one step 1=one := by
  intro motive zero one step
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBinaryRecExact.recFromOneOne certificate zero one step
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_8572ec19302a
#print axioms Peanlib.FinFunctionExact.exact_222300eae329
#print axioms Peanlib.FinFunctionExact.exact_fb200df969ff
#print axioms Peanlib.FinFunctionExact.exact_b211c123818f
#print axioms Peanlib.FinFunctionExact.exact_4d0ffbb67351
#print axioms Peanlib.FinFunctionExact.exact_8436ff993d51
#print axioms Peanlib.FinFunctionExact.exact_fe754b8c28e9
