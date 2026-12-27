import FaulhaberFixedSignedBernoulliSupport
import FaulCompleteFixedBernoulliBothFormal
import Lean.Util.CollectAxioms
namespace Peanlib.FaulhaberFixedBernoulliExact
open Peanlib.FaulhaberFixedSignedBernoulliSupport Peanlib.FaulhaberFixedBernoulliSupport Peanlib.BernoulliMirror Peanlib.BernGraph Peanlib.BernInterpret Peanlib.BernRational Peanlib.FaulhaberGraph Peanlib.RatCoreBridge
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : NC Cert (NC FixedCert FixedSignedCert) := Peanlib.FaulCompleteFixedBernoulliBothFormal.exportedNegative
theorem exactP0 : cleanBern 0=rnat 1 := natZero (nleft checked) (nleft (nright checked))
theorem exactP1 : cleanBern 1=frac 1 2 := natOne (nleft checked) (nleft (nright checked))
theorem exactP2 : cleanBern 2=frac 1 6 := natTwo (nleft checked) (nleft (nright checked))
theorem exactP3 : cleanBern 3=rzero := natThree (nleft checked) (nleft (nright checked))
theorem exactP4 : cleanBern 4=frac (-1) 30 := natFour (nleft checked) (nleft (nright checked))
theorem exactS0 : cleanSignedBern 0=rnat 1 := Peanlib.FaulhaberFixedSignedBernoulliSupport.signedZero (nleft checked) (nright (nright checked))
theorem exactS1 : cleanSignedBern 1=frac (-1) 2 := Peanlib.FaulhaberFixedSignedBernoulliSupport.signedOne (nleft checked) (nright (nright checked))
theorem exactS2 : cleanSignedBern 2=frac 1 6 := Peanlib.FaulhaberFixedSignedBernoulliSupport.signedTwo (nleft checked) (nright (nright checked))
end Peanlib.FaulhaberFixedBernoulliExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := #[(`bernoulli'_zero,`Peanlib.FaulhaberFixedBernoulliExact.exactP0),(`bernoulli'_one,`Peanlib.FaulhaberFixedBernoulliExact.exactP1),(`bernoulli'_two,`Peanlib.FaulhaberFixedBernoulliExact.exactP2),(`bernoulli'_three,`Peanlib.FaulhaberFixedBernoulliExact.exactP3),(`bernoulli'_four,`Peanlib.FaulhaberFixedBernoulliExact.exactP4),(`bernoulli_zero,`Peanlib.FaulhaberFixedBernoulliExact.exactS0),(`bernoulli_one,`Peanlib.FaulhaberFixedBernoulliExact.exactS1),(`bernoulli_two,`Peanlib.FaulhaberFixedBernoulliExact.exactS2)]
  for (source,proof) in pairs do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.FaulhaberFixedBernoulliExact.checked
#print axioms Peanlib.FaulhaberFixedBernoulliExact.exactP0
#print axioms Peanlib.FaulhaberFixedBernoulliExact.exactP1
#print axioms Peanlib.FaulhaberFixedBernoulliExact.exactP2
#print axioms Peanlib.FaulhaberFixedBernoulliExact.exactP3
#print axioms Peanlib.FaulhaberFixedBernoulliExact.exactP4
#print axioms Peanlib.FaulhaberFixedBernoulliExact.exactS0
#print axioms Peanlib.FaulhaberFixedBernoulliExact.exactS1
#print axioms Peanlib.FaulhaberFixedBernoulliExact.exactS2
