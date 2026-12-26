import BernConvSupport
import BernCombinedFormal
import Lean.Util.CollectAxioms
namespace Peanlib.BernNativeExact
open Peanlib.BernGraph Peanlib.BernRational Peanlib.BernInterpret Peanlib.BernoulliMirror Peanlib.BernRecExactSupport Peanlib.BernConvSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : Full := Peanlib.BernCombinedFormal.exportedNegative
theorem finRec : ∀ n:Nat,cleanBern n=rsub ac rone (cleanFin n fun k=>rmul pc (cleanCoeff n k.val) (cleanBern k.val)) := fromGraph (nleft checked)
theorem rangeRec : ∀ n:Nat,cleanBern n=rsub ac rone (cleanRange n fun k=>rmul pc (cleanCoeff n k) (cleanBern k)) := fromGraphRange (nleft checked)
theorem convolutionExact : ∀ n:Nat,cleanRange n (fun k=>rmul pc (rnat (Nat.choose n k)) (cleanBern k))=rnat n := convolution checked
end Peanlib.BernNativeExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`bernoulli'_def',`Peanlib.BernNativeExact.finRec),(`bernoulli'_def,`Peanlib.BernNativeExact.rangeRec),(`sum_bernoulli',`Peanlib.BernNativeExact.convolutionExact)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch: {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.BernNativeExact.checked
#print axioms Peanlib.BernNativeExact.finRec
#print axioms Peanlib.BernNativeExact.rangeRec
#print axioms Peanlib.BernNativeExact.convolutionExact
