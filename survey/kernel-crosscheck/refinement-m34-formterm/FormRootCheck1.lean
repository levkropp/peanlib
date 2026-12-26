import FormRootData
open Lean4Lean CompactDependent RestrictedDependent TypedIota
namespace RootCompose.Form
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem allExists : (fromForm 2 119 g allR allMid).isSome=true := by decide +kernel
theorem eqExists : (fromForm 3 105 g eqR eFinal).isSome=true := by decide +kernel
#print axioms allExists
#print axioms eqExists
end RootCompose.Form
