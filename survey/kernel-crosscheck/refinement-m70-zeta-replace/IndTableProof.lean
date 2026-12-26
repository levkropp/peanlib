import IndTablesExpected
import ModelReplay
namespace IndFixture
open RustInd RustByteGate RustTypedReadback SleanMetadata RustLevelFlags
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem actual_names : nameTable (indRows.length+1) indRows=some expectNames := by rfl
theorem actual_raw_tables : readIndTables indRows=some expectTables := by
  simp only [readIndTables,exact_model_replay]
  rw [actual_names]
  rfl
#print axioms actual_names
#print axioms actual_raw_tables
end IndFixture
