import FormRootCheck0
import FormRootCheck1
open Lean4Lean CompactDependent RestrictedDependent TypedIota
namespace RootCompose
namespace Form
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem ri : Eq g impR impMid := extract _ impExists
theorem rb : Eq g botR (.bvar 5) := extract _ botExists
theorem ra : Eq g allR allMid := extract _ allExists
theorem re : Eq g eqR eFinal := extract _ eqExists

theorem allHead : FormTermAuthority.env.HasType 0 (g.map erase) (erase allH) (erase (fn [N] N)) :=
  infer_sound (by decide +kernel)
theorem impHead : FormTermAuthority.env.HasType 0 (g.map erase) (erase impH) (erase (fn [N,N] N)) :=
  infer_sound (by decide +kernel)

theorem root_sound : Eq g impR final := by
  have hA : Eq g allMid allFinal := by exact .appDF allHead re
  have hA' : Eq g allR allFinal := .trans ra hA
  have hI : Eq g impMid final := by exact .appDF (.appDF impHead rb) hA'
  exact .trans ri hI

#print axioms impExists
#print axioms botExists
#print axioms allExists
#print axioms eqExists
#print axioms root_sound
end Form
end RootCompose
