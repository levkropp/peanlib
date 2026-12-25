import ActualEvalBound
open ActualEval
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem exact512 : runActual=some (222,145,2,512) := by decide +kernel
#print axioms exact512