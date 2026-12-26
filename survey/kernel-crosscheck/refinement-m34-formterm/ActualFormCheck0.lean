import ActualForm
namespace ActualFormCheck0
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem pass0 : ActualForm.oneCase 0=some true := by decide +kernel
#print axioms pass0
theorem pass1 : ActualForm.oneCase 1=some true := by decide +kernel
#print axioms pass1
end ActualFormCheck0
