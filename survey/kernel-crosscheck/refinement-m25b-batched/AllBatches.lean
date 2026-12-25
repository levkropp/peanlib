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
import Batch15
import Batch16
import Batch17
import Batch18
import Batch19
import Batch20
import Batch21
import Batch22
import Batch23
import Batch24
import Batch25
import Batch26
import Batch27
import Batch28
import Batch29
import Batch30
import Batch31
import Batch32
open Lean4Lean CompactDependent SubReadback
namespace AllSubBatches
def cases : List (Nat × Nat × Nat × RExpr × RExpr) :=
  SubBatch00.cases ++
  SubBatch01.cases ++
  SubBatch02.cases ++
  SubBatch03.cases ++
  SubBatch04.cases ++
  SubBatch05.cases ++
  SubBatch06.cases ++
  SubBatch07.cases ++
  SubBatch08.cases ++
  SubBatch09.cases ++
  SubBatch10.cases ++
  SubBatch11.cases ++
  SubBatch12.cases ++
  SubBatch13.cases ++
  SubBatch14.cases ++
  SubBatch15.cases ++
  SubBatch16.cases ++
  SubBatch17.cases ++
  SubBatch18.cases ++
  SubBatch19.cases ++
  SubBatch20.cases ++
  SubBatch21.cases ++
  SubBatch22.cases ++
  SubBatch23.cases ++
  SubBatch24.cases ++
  SubBatch25.cases ++
  SubBatch26.cases ++
  SubBatch27.cases ++
  SubBatch28.cases ++
  SubBatch29.cases ++
  SubBatch30.cases ++
  SubBatch31.cases ++
  SubBatch32.cases
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem count : cases.length=2053 := by decide
theorem all_complete : cases.all (fun e => (SubReadback.compare e.2.2.2.1 e.2.2.2.2).isSome)=true := by
  unfold cases
  simp only [List.all_append]
  have h00 := SubBatch00.complete
  unfold SubBatch00.checked at h00
  have h01 := SubBatch01.complete
  unfold SubBatch01.checked at h01
  have h02 := SubBatch02.complete
  unfold SubBatch02.checked at h02
  have h03 := SubBatch03.complete
  unfold SubBatch03.checked at h03
  have h04 := SubBatch04.complete
  unfold SubBatch04.checked at h04
  have h05 := SubBatch05.complete
  unfold SubBatch05.checked at h05
  have h06 := SubBatch06.complete
  unfold SubBatch06.checked at h06
  have h07 := SubBatch07.complete
  unfold SubBatch07.checked at h07
  have h08 := SubBatch08.complete
  unfold SubBatch08.checked at h08
  have h09 := SubBatch09.complete
  unfold SubBatch09.checked at h09
  have h10 := SubBatch10.complete
  unfold SubBatch10.checked at h10
  have h11 := SubBatch11.complete
  unfold SubBatch11.checked at h11
  have h12 := SubBatch12.complete
  unfold SubBatch12.checked at h12
  have h13 := SubBatch13.complete
  unfold SubBatch13.checked at h13
  have h14 := SubBatch14.complete
  unfold SubBatch14.checked at h14
  have h15 := SubBatch15.complete
  unfold SubBatch15.checked at h15
  have h16 := SubBatch16.complete
  unfold SubBatch16.checked at h16
  have h17 := SubBatch17.complete
  unfold SubBatch17.checked at h17
  have h18 := SubBatch18.complete
  unfold SubBatch18.checked at h18
  have h19 := SubBatch19.complete
  unfold SubBatch19.checked at h19
  have h20 := SubBatch20.complete
  unfold SubBatch20.checked at h20
  have h21 := SubBatch21.complete
  unfold SubBatch21.checked at h21
  have h22 := SubBatch22.complete
  unfold SubBatch22.checked at h22
  have h23 := SubBatch23.complete
  unfold SubBatch23.checked at h23
  have h24 := SubBatch24.complete
  unfold SubBatch24.checked at h24
  have h25 := SubBatch25.complete
  unfold SubBatch25.checked at h25
  have h26 := SubBatch26.complete
  unfold SubBatch26.checked at h26
  have h27 := SubBatch27.complete
  unfold SubBatch27.checked at h27
  have h28 := SubBatch28.complete
  unfold SubBatch28.checked at h28
  have h29 := SubBatch29.complete
  unfold SubBatch29.checked at h29
  have h30 := SubBatch30.complete
  unfold SubBatch30.checked at h30
  have h31 := SubBatch31.complete
  unfold SubBatch31.checked at h31
  have h32 := SubBatch32.complete
  unfold SubBatch32.checked at h32
  simp [h00,h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32]
theorem each_case (e : Nat × Nat × Nat × RExpr × RExpr) (h : e ∈ cases) :
    SubEnv.full.env.IsDefEq 0 [] (erase e.2.2.2.1) (erase e.2.2.2.2) PermitsModel.T :=
  compare_sound (List.all_eq_true.mp all_complete e h)
#print axioms count
#print axioms all_complete
#print axioms each_case
end AllSubBatches
