import Batch00
import Batch01
import Batch02
import Batch03
import Batch04
import Batch05
import Batch06
import Batch07
import Batch08
import Batch09
import Batch10
import Batch11
import Batch12
import Batch13
import Batch14
open Lean4Lean CompactDependent EqCompose
namespace AllEqBatches
def cases : List (Nat × Nat × Nat × RExpr × RExpr) :=
  EqBatch00.cases ++
  EqBatch01.cases ++
  EqBatch02.cases ++
  EqBatch03.cases ++
  EqBatch04.cases ++
  EqBatch05.cases ++
  EqBatch06.cases ++
  EqBatch07.cases ++
  EqBatch08.cases ++
  EqBatch09.cases ++
  EqBatch10.cases ++
  EqBatch11.cases ++
  EqBatch12.cases ++
  EqBatch13.cases ++
  EqBatch14.cases
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem count : cases.length=956 := by decide
theorem all_complete : cases.all (fun e => (EqCompose.compare e.2.2.2.1 e.2.2.2.2).isSome)=true := by
  unfold cases
  simp only [List.all_append]
  have h00 := EqBatch00.complete
  unfold EqBatch00.checked at h00
  have h01 := EqBatch01.complete
  unfold EqBatch01.checked at h01
  have h02 := EqBatch02.complete
  unfold EqBatch02.checked at h02
  have h03 := EqBatch03.complete
  unfold EqBatch03.checked at h03
  have h04 := EqBatch04.complete
  unfold EqBatch04.checked at h04
  have h05 := EqBatch05.complete
  unfold EqBatch05.checked at h05
  have h06 := EqBatch06.complete
  unfold EqBatch06.checked at h06
  have h07 := EqBatch07.complete
  unfold EqBatch07.checked at h07
  have h08 := EqBatch08.complete
  unfold EqBatch08.checked at h08
  have h09 := EqBatch09.complete
  unfold EqBatch09.checked at h09
  have h10 := EqBatch10.complete
  unfold EqBatch10.checked at h10
  have h11 := EqBatch11.complete
  unfold EqBatch11.checked at h11
  have h12 := EqBatch12.complete
  unfold EqBatch12.checked at h12
  have h13 := EqBatch13.complete
  unfold EqBatch13.checked at h13
  have h14 := EqBatch14.complete
  unfold EqBatch14.checked at h14
  simp [h00,h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14]
theorem each_case (e : Nat × Nat × Nat × RExpr × RExpr) (h : e ∈ cases) :
    EqCompose.ext.IsDefEq 0 [] (erase e.2.2.2.1) (erase e.2.2.2.2) (.sort .zero) :=
  compare_sound (List.all_eq_true.mp all_complete e h)
#print axioms count
#print axioms all_complete
#print axioms each_case
end AllEqBatches
