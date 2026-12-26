import RootFactorSupport
import V2Proof_v2_nat_sq_sub_sq
import Mathlib.Data.Nat.Init
import V2Aux_power_total
namespace V2Proof_v2_nat_sq_sub_sq
open RootExtract.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem original : ∀ (a b:Nat), Nat.pow a 2 - Nat.pow b 2 = (a+b)*(a-b) := by
  intro a b
  let aa:=Nat.pow a 2
  let bb:=Nat.pow b 2
  exact exportedNegative a b aa bb (aa-bb) (a-b) ((nPowerIff V2Aux_power_total.exportedNegative a 2 aa).mpr rfl) ((nPowerIff V2Aux_power_total.exportedNegative b 2 bb).mpr rfl) ((nsubIff aa bb (aa-bb)).mpr rfl) ((nsubIff a b (a-b)).mpr rfl)
end V2Proof_v2_nat_sq_sub_sq
#print axioms V2Proof_v2_nat_sq_sub_sq.original
