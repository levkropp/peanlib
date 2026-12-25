import ActualEvalSmall
open ActualEval
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem exactSmall : runActual=some (7,7,1,16) := by decide +kernel
#print axioms exactSmall