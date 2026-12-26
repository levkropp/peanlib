import FormRootData
open Lean4Lean CompactDependent RestrictedDependent TypedIota
namespace RootCompose.Form
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem impExists : (fromForm 0 113 g impR impMid).isSome=true := by decide +kernel
theorem botExists : (fromForm 1 97 g botR (.bvar 5)).isSome=true := by decide +kernel
#print axioms impExists
#print axioms botExists
end RootCompose.Form
