import SecondTask
import SecondOriginalData
import SecondPlan
open Peanis CompactPA
namespace SecondProof
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem exactTarget : SecondTask.formula = SecondOriginalData.target := rfl
theorem exactCertificate : verified SecondTask.formula SecondPlan.rows SecondPlan.root = some SecondOriginalData.certificate := rfl
theorem actualAccept : accept .pa SecondTask.formula SecondOriginalData.certificate = true := verify_sound exactCertificate
theorem derives : Derives .pa [] SecondTask.formula := verify_derives exactCertificate
#print axioms exactTarget
#print axioms exactCertificate
#print axioms actualAccept
#print axioms derives
end SecondProof
