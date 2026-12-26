import ActualForm
namespace ActualFormCheck1
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem pass2 : ActualForm.oneCase 2=some true := by decide +kernel
#print axioms pass2
theorem pass3 : ActualForm.oneCase 3=some true := by decide +kernel
#print axioms pass3
end ActualFormCheck1
