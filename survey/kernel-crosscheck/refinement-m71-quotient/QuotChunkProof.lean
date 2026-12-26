import QuotRawTables
namespace RustQuot
open RustByteGate RustTypedReadback RustLevelFlags SleanMetadata QuotFixture
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem actual_quot_names : nameTable 26 quotRows=some quotNames := by rfl

def levelEntries (rows : List WRow) : List (Nat×RawLevel) :=
  (0,.zero)::rows.filterMap fun r=>match r with
  | .levelParam i n=>some (i,.param n)
  | .levelSucc i a=>some (i,.succ a)
  | .levelMax i a b=>some (i,.max a b)
  | .levelIMax i a b=>some (i,.imax a b)
  | _=>none

theorem actual_quot_levels :
    replayLevels (List.replicate 4 none) (levelEntries quotRows)=some quotLevels := by rfl
theorem chunk20_exact : readRaw quotNames quotLevels raw0 chunk20=some raw20 := by rfl
theorem chunk40_exact : readRaw quotNames quotLevels raw20 chunk40=some raw40 := by rfl
theorem chunk60_exact : readRaw quotNames quotLevels raw40 chunk60=some raw60 := by rfl
theorem chunk80_exact : readRaw quotNames quotLevels raw60 chunk80=some raw80 := by rfl
theorem chunk100_exact : readRaw quotNames quotLevels raw80 chunk100=some raw100 := by rfl
theorem chunk120_exact : readRaw quotNames quotLevels raw100 chunk120=some raw120 := by rfl
theorem chunk121_exact : readRaw quotNames quotLevels raw120 chunk121=some raw121 := by rfl
theorem quot_chunks : quotRows=chunk20++(chunk40++(chunk60++(chunk80++(chunk100++(chunk120++chunk121))))) := by rfl
#print axioms actual_quot_names
#print axioms actual_quot_levels
#print axioms chunk20_exact
#print axioms chunk40_exact
#print axioms chunk60_exact
#print axioms chunk80_exact
#print axioms chunk100_exact
#print axioms chunk120_exact
#print axioms chunk121_exact
#print axioms quot_chunks
end RustQuot
