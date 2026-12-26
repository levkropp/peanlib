import FirstBound
open Lean WholeSource
namespace FirstKernelEnvelope
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem exactShape : (FastNativeEnvelope.run FirstTraceData.data.frames).isSome = true := by decide
#print axioms exactShape
end FirstKernelEnvelope
