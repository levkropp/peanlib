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
open Lean4Lean CompactDependent PermitsReadback
namespace AllPermitBatches
def cases : List (Nat × Nat × Nat × RExpr × RExpr) :=
  PermitBatch00.cases ++
  PermitBatch01.cases ++
  PermitBatch02.cases ++
  PermitBatch03.cases ++
  PermitBatch04.cases ++
  PermitBatch05.cases ++
  PermitBatch06.cases ++
  PermitBatch07.cases ++
  PermitBatch08.cases ++
  PermitBatch09.cases ++
  PermitBatch10.cases ++
  PermitBatch11.cases ++
  PermitBatch12.cases ++
  PermitBatch13.cases ++
  PermitBatch14.cases
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem count : cases.length=956 := by decide
theorem all_complete : cases.all (fun e => (readTruePermit e.2.2.2.1 e.2.2.2.2).isSome)=true := by
  unfold cases
  simp only [List.all_append]
  have h00 := PermitBatch00.complete
  unfold PermitBatch00.checked at h00
  have h01 := PermitBatch01.complete
  unfold PermitBatch01.checked at h01
  have h02 := PermitBatch02.complete
  unfold PermitBatch02.checked at h02
  have h03 := PermitBatch03.complete
  unfold PermitBatch03.checked at h03
  have h04 := PermitBatch04.complete
  unfold PermitBatch04.checked at h04
  have h05 := PermitBatch05.complete
  unfold PermitBatch05.checked at h05
  have h06 := PermitBatch06.complete
  unfold PermitBatch06.checked at h06
  have h07 := PermitBatch07.complete
  unfold PermitBatch07.checked at h07
  have h08 := PermitBatch08.complete
  unfold PermitBatch08.checked at h08
  have h09 := PermitBatch09.complete
  unfold PermitBatch09.checked at h09
  have h10 := PermitBatch10.complete
  unfold PermitBatch10.checked at h10
  have h11 := PermitBatch11.complete
  unfold PermitBatch11.checked at h11
  have h12 := PermitBatch12.complete
  unfold PermitBatch12.checked at h12
  have h13 := PermitBatch13.complete
  unfold PermitBatch13.checked at h13
  have h14 := PermitBatch14.complete
  unfold PermitBatch14.checked at h14
  simp [h00,h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14]
theorem each_case (e : Nat × Nat × Nat × RExpr × RExpr) (h : e ∈ cases) :
    PermitsEnv.full.env.IsDefEq 0 [] (erase e.2.2.2.1) (erase e.2.2.2.2) PermitsModel.B :=
  readTruePermit_sound (List.all_eq_true.mp all_complete e h)
#print axioms count
#print axioms all_complete
#print axioms each_case
end AllPermitBatches
