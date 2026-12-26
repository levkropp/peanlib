import ActualForm
namespace ActualFormCheck2
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem neg0 : ActualForm.oneNegative 0=some true := by decide +kernel
#print axioms neg0
theorem neg1 : ActualForm.oneNegative 1=some true := by decide +kernel
#print axioms neg1
theorem neg2 : ActualForm.oneNegative 2=some true := by decide +kernel
#print axioms neg2
theorem neg3 : ActualForm.oneNegative 3=some true := by decide +kernel
#print axioms neg3
end ActualFormCheck2
