import FirstAuthority
import FirstTraceData
import ClosedTraceVerifierProved
open Lean WholeSource
namespace FirstVerified

def authority : Authority := ⟨`GenuineReceipt.directProof,FirstAuthority.expectedType,`FirstVerified,`FirstVerified.replayed⟩
run_cmd do
 let e←getEnv
 unless (e.find? `GenuineReceipt.directProof).isNone do throwError "preexisting actual target proof is forbidden"
 logInfo "confirmed independent verifier environment contains no candidate theorem"
 ClosedTraceVerifierProved.verify authority FirstTraceData.data

theorem exactTarget : FirstAuthority.statement := replayed
#print axioms replayed
#print axioms exactTarget
run_cmd do
 let e←getEnv
 unless (e.find? `GenuineReceipt.directProof).isNone do throwError "candidate theorem was inadvertently imported or registered"
 logInfo "original candidate theorem still absent; distinct independently checked authorized proof published"
end FirstVerified