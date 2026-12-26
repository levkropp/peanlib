import SecondAuthority
import SecondTraceData
import ClosedTraceVerifierProved
open Lean WholeSource
namespace SecondVerified

def authority : Authority := ⟨`SecondReceipt.directProof,SecondAuthority.expectedType,`SecondVerified,`SecondVerified.replayed⟩
run_cmd do
 let e←getEnv
 unless (e.find? `SecondReceipt.directProof).isNone do throwError "preexisting actual target proof is forbidden"
 logInfo "confirmed independent verifier environment contains no candidate theorem"
 ClosedTraceVerifierProved.verify authority SecondTraceData.data

theorem exactTarget : SecondAuthority.statement := replayed
#print axioms replayed
#print axioms exactTarget
run_cmd do
 let e←getEnv
 unless (e.find? `SecondReceipt.directProof).isNone do throwError "candidate theorem was inadvertently imported or registered"
 logInfo "original candidate theorem still absent; distinct independently checked authorized proof published"
end SecondVerified