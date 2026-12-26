import FirstBound
open Lean
namespace FirstKernelGate
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem exactNativeGate : BoundPA.nativeGate FirstTraceData.data FirstBound.nativeName FirstBound.exactFormula = true := by decide
#print axioms exactNativeGate
theorem exactAccepted : BoundPA.accepted FirstTraceData.data FirstBound.nativeName FirstBound.exactFormula FirstPlan.rows FirstPlan.root = some FirstOriginalData.certificate := by
  unfold BoundPA.accepted
  rw [exactNativeGate]
  exact FirstBound.exactCertificate
#print axioms exactAccepted
end FirstKernelGate
