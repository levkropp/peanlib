import FirstTask
import FirstOriginalData
import FirstPlan
open Peanis CompactPA
namespace FirstProof
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem exactTarget : FirstTask.formula = FirstOriginalData.target := rfl
theorem exactCertificate : verified FirstTask.formula FirstPlan.rows FirstPlan.root = some FirstOriginalData.certificate := rfl
theorem actualAccept : accept .pa FirstTask.formula FirstOriginalData.certificate = true := verify_sound exactCertificate
theorem derives : Derives .pa [] FirstTask.formula := verify_derives exactCertificate
#print axioms exactTarget
#print axioms exactCertificate
#print axioms actualAccept
#print axioms derives
end FirstProof
