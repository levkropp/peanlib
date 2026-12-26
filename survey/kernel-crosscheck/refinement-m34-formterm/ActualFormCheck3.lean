import ActualForm
namespace ActualFormCheck3
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem neg4 : ActualForm.oneNegative 4=some true := by decide +kernel
#print axioms neg4
theorem neg5 : ActualForm.oneNegative 5=some true := by decide +kernel
#print axioms neg5
theorem neg6 : ActualForm.oneNegative 6=some true := by decide +kernel
#print axioms neg6
end ActualFormCheck3
