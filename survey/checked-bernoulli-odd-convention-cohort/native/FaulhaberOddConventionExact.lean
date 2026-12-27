import FaulhaberOddConventionSupport
import FaulCompleteOddConventionFormal
import Lean.Util.CollectAxioms
namespace Peanlib.FaulhaberOddConventionExact
open Peanlib.FaulhaberOddSupport Peanlib.FaulhaberOddConventionSupport Peanlib.BernoulliMirror Peanlib.BernGraph Peanlib.BernInterpret Peanlib.BernRational Peanlib.FaulhaberGraph Peanlib.RatCoreBridge
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : NC Cert ConventionCert := Peanlib.FaulCompleteOddConventionFormal.exportedNegative
theorem exactOddPositive {n:Nat}(h:cleanOdd n)(hlt:1<n):cleanBern n=rzero := exactOdd (nleft checked) (oddFromConvention (nright checked)) h hlt
theorem exactSigned {n:Nat}(h:cleanOdd n)(hlt:1<n):cleanSignedBern n=rzero := exactSignedOdd (nleft checked) (nright checked) h hlt
theorem exactConventionAwayOne {n:Nat}(hn:n≠1):cleanSignedBern n=cleanBern n := exactConvention (nleft checked) (nright checked) hn
end Peanlib.FaulhaberOddConventionExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`bernoulli'_eq_zero_of_odd,`Peanlib.FaulhaberOddConventionExact.exactOddPositive),(`bernoulli_eq_zero_of_odd,`Peanlib.FaulhaberOddConventionExact.exactSigned),(`bernoulli_eq_bernoulli'_of_ne_one,`Peanlib.FaulhaberOddConventionExact.exactConventionAwayOne)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.FaulhaberOddConventionExact.checked
#print axioms Peanlib.FaulhaberOddConventionExact.exactOddPositive
#print axioms Peanlib.FaulhaberOddConventionExact.exactSigned
#print axioms Peanlib.FaulhaberOddConventionExact.exactConventionAwayOne
