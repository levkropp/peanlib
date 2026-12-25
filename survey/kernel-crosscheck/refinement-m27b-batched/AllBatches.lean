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
open Lean4Lean CompactDependent FormReadback
namespace AllFormBatches
def cases : List (Nat × Nat × Nat × RExpr × RExpr) :=
  FormBatch00.cases ++
  FormBatch01.cases ++
  FormBatch02.cases ++
  FormBatch03.cases ++
  FormBatch04.cases ++
  FormBatch05.cases ++
  FormBatch06.cases ++
  FormBatch07.cases ++
  FormBatch08.cases ++
  FormBatch09.cases ++
  FormBatch10.cases ++
  FormBatch11.cases ++
  FormBatch12.cases ++
  FormBatch13.cases
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem count : cases.length=858 := by decide
theorem all_complete : cases.all (fun e => (FormReadback.compare e.2.2.2.1 e.2.2.2.2).isSome)=true := by
  unfold cases
  simp only [List.all_append]
  have h00 := FormBatch00.complete
  unfold FormBatch00.checked at h00
  have h01 := FormBatch01.complete
  unfold FormBatch01.checked at h01
  have h02 := FormBatch02.complete
  unfold FormBatch02.checked at h02
  have h03 := FormBatch03.complete
  unfold FormBatch03.checked at h03
  have h04 := FormBatch04.complete
  unfold FormBatch04.checked at h04
  have h05 := FormBatch05.complete
  unfold FormBatch05.checked at h05
  have h06 := FormBatch06.complete
  unfold FormBatch06.checked at h06
  have h07 := FormBatch07.complete
  unfold FormBatch07.checked at h07
  have h08 := FormBatch08.complete
  unfold FormBatch08.checked at h08
  have h09 := FormBatch09.complete
  unfold FormBatch09.checked at h09
  have h10 := FormBatch10.complete
  unfold FormBatch10.checked at h10
  have h11 := FormBatch11.complete
  unfold FormBatch11.checked at h11
  have h12 := FormBatch12.complete
  unfold FormBatch12.checked at h12
  have h13 := FormBatch13.complete
  unfold FormBatch13.checked at h13
  simp [h00,h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13]
theorem each_case (e : Nat × Nat × Nat × RExpr × RExpr) (h : e ∈ cases) :
    FormEnv.full.env.IsDefEq 0 [] (erase e.2.2.2.1) (erase e.2.2.2.2) PermitsModel.F :=
  compare_sound (List.all_eq_true.mp all_complete e h)
#print axioms count
#print axioms all_complete
#print axioms each_case
end AllFormBatches
