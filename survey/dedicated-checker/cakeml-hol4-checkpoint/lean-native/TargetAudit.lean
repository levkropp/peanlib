import AuthorizedCarryTarget
open AuthorizedCarryTarget
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_target_rfl : expectedTarget = some authorizedFormula := rfl
#print axioms exact_target_rfl
#print axioms expectedTarget
#print axioms authorizedFormula
#print axioms PAData.runData
#print axioms PAData.step
#print axioms PAData.construct
