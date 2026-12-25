import Global
namespace StockRulesCertificate
open FixedBaseline

def fixedTarget : Nat := 23
def fixedBlocks : List Block := [
  {names := [1, 9, 10], external := [], internal := [1, 9], kind := .inductive, allowed := true, key := 0},
  {names := [15, 16, 17, 18], external := [], internal := [15, 16, 17], kind := .inductive, allowed := true, key := 1},
  {names := [21], external := [1, 9], internal := [], kind := .defn, allowed := true, key := 2},
  {names := [23], external := [1, 15, 16, 17, 18, 21], internal := [], kind := .thm, allowed := true, key := 3},
  {names := [26], external := [1, 15, 16, 17, 18, 21], internal := [], kind := .thm, allowed := true, key := 4},
  {names := [27, 28], external := [], internal := [27], kind := .inductive, allowed := true, key := 5},
  {names := [29], external := [27], internal := [], kind := .defn, allowed := true, key := 6},
  {names := [30, 32, 33, 35], external := [29], internal := [30, 32, 33], kind := .inductive, allowed := true, key := 7},
  {names := [38], external := [1, 21, 29, 30, 32, 33, 35], internal := [], kind := .thm, allowed := true, key := 8},
  {names := [40], external := [1, 21, 29, 30, 32, 33, 35], internal := [], kind := .thm, allowed := true, key := 9},
  {names := [41, 42, 43, 45], external := [], internal := [41, 42, 43, 45], kind := .inductive, allowed := true, key := 10},
  {names := [49, 58, 60], external := [41], internal := [49, 58], kind := .inductive, allowed := true, key := 11},
  {names := [62], external := [41, 49], internal := [], kind := .defn, allowed := true, key := 12},
  {names := [64], external := [41, 49, 58], internal := [], kind := .defn, allowed := true, key := 13},
  {names := [65], external := [1, 21, 41, 43, 45, 62, 64], internal := [], kind := .thm, allowed := true, key := 14},
  {names := [68], external := [1, 21, 41, 43, 45, 62, 64], internal := [], kind := .thm, allowed := true, key := 15},
  {names := [69], external := [29, 30, 32, 33, 35], internal := [], kind := .defn, allowed := true, key := 16},
  {names := [70], external := [15, 16, 17, 29, 30, 69], internal := [], kind := .defn, allowed := true, key := 17},
  {names := [77], external := [1, 15, 17, 21, 33, 70], internal := [], kind := .thm, allowed := true, key := 18},
  {names := [83], external := [1, 15, 16, 21, 29, 32, 70], internal := [], kind := .thm, allowed := true, key := 19},
  {names := [88, 89, 90], external := [], internal := [88, 89], kind := .inductive, allowed := true, key := 20},
  {names := [92], external := [88], internal := [], kind := .defn, allowed := true, key := 21},
  {names := [93], external := [15, 16, 17, 18], internal := [], kind := .defn, allowed := true, key := 22},
  {names := [94], external := [89, 92], internal := [], kind := .defn, allowed := true, key := 23},
  {names := [96], external := [15, 16, 17, 92, 93, 94], internal := [], kind := .defn, allowed := true, key := 24},
  {names := [95], external := [15, 16, 92, 96], internal := [], kind := .defn, allowed := true, key := 25},
  {names := [105], external := [1, 15, 16, 21, 95], internal := [], kind := .thm, allowed := true, key := 26},
  {names := [110], external := [1, 15, 17, 21, 95], internal := [], kind := .thm, allowed := true, key := 27},
  {names := [112], external := [15, 16, 17, 92, 93, 94], internal := [], kind := .defn, allowed := true, key := 28},
  {names := [121], external := [15, 17, 92, 112], internal := [], kind := .defn, allowed := true, key := 29},
  {names := [122], external := [1, 15, 16, 21, 121], internal := [], kind := .thm, allowed := true, key := 30},
  {names := [123], external := [1, 15, 17, 21, 121], internal := [], kind := .thm, allowed := true, key := 31},
  {names := [128], external := [1, 30], internal := [], kind := .defn, allowed := true, key := 32},
  {names := [130], external := [15, 16, 17, 92, 93, 94], internal := [], kind := .defn, allowed := true, key := 33},
  {names := [146], external := [15, 93], internal := [], kind := .defn, allowed := true, key := 34},
  {names := [153], external := [1, 10], internal := [], kind := .defn, allowed := true, key := 35},
  {names := [161], external := [1, 15, 93, 146, 153], internal := [], kind := .defn, allowed := true, key := 36},
  {names := [129], external := [1, 15, 16, 17, 21, 27, 30, 32, 33, 92, 130, 161], internal := [], kind := .defn, allowed := true, key := 37},
  {names := [164], external := [15, 128, 129], internal := [], kind := .defn, allowed := true, key := 38},
  {names := [165], external := [1, 15, 17, 21, 70, 164], internal := [], kind := .thm, allowed := true, key := 39},
  {names := [166], external := [1, 15, 16, 17, 21, 70, 164], internal := [], kind := .thm, allowed := true, key := 40},
  {names := [167], external := [1, 15, 16, 17, 21, 70, 164], internal := [], kind := .thm, allowed := true, key := 41},
  {names := [168], external := [1, 15, 16, 17, 21, 70, 164], internal := [], kind := .thm, allowed := true, key := 42},
  {names := [169], external := [1, 21, 41, 62, 64], internal := [], kind := .thm, allowed := true, key := 43},
  {names := [170], external := [], internal := [], kind := .defn, allowed := true, key := 44},
  {names := [171, 176, 178], external := [170], internal := [171, 176], kind := .inductive, allowed := true, key := 45},
  {names := [179], external := [170, 171], internal := [], kind := .defn, allowed := true, key := 46},
  {names := [180, 181, 183], external := [], internal := [180, 181], kind := .inductive, allowed := true, key := 47},
  {names := [184], external := [180], internal := [], kind := .defn, allowed := true, key := 48},
  {names := [185], external := [171, 176, 180, 184], internal := [], kind := .defn, allowed := true, key := 49},
  {names := [194, 195, 198], external := [], internal := [194, 195], kind := .inductive, allowed := true, key := 50},
  {names := [199], external := [41, 45, 88, 194], internal := [], kind := .defn, allowed := true, key := 51},
  {names := [201], external := [41, 42, 43, 45, 88, 89, 194, 195, 199], internal := [], kind := .defn, allowed := true, key := 52},
  {names := [200], external := [41, 194, 199, 201], internal := [], kind := .defn, allowed := true, key := 53},
  {names := [203], external := [41, 42, 43, 45], internal := [], kind := .defn, allowed := true, key := 54},
  {names := [205], external := [41, 42, 43, 203], internal := [], kind := .defn, allowed := true, key := 55},
  {names := [229], external := [41, 42, 43, 194, 199, 205], internal := [], kind := .defn, allowed := true, key := 56},
  {names := [204], external := [41, 200, 229], internal := [], kind := .defn, allowed := true, key := 57},
  {names := [234], external := [41, 180, 181, 204], internal := [], kind := .defn, allowed := true, key := 58},
  {names := [235], external := [1, 21, 41, 179, 185, 204, 234], internal := [], kind := .thm, allowed := true, key := 59},
  {names := [236], external := [1, 21, 41, 42, 204], internal := [], kind := .thm, allowed := true, key := 60},
  {names := [237], external := [1, 21, 41, 43, 204], internal := [], kind := .thm, allowed := true, key := 61}
]
def fixedClasses : List Class := [.matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched, .matched]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fixed_plan_check :
    run (entries fixedBlocks) 0 [] [] fixedBlocks = some fixedClasses := by
  decide
theorem fixed_plan : ValidPlan (entries fixedBlocks) 0 [] [] fixedBlocks fixedClasses := run_sound fixed_plan_check
theorem fixed_unique : (allNames fixedBlocks).Nodup := by simpa using plan_global_unique fixed_plan (by simp)
set_option maxRecDepth 1000000 in
theorem fixed_target_present : fixedTarget ∈ allNames fixedBlocks := by decide
#print axioms fixed_target_present
#print axioms fixed_plan_check
#print axioms fixed_plan
#print axioms fixed_unique
end StockRulesCertificate
