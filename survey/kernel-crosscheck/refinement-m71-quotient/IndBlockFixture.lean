import IndConcrete
namespace IndFixture
open Lean4Lean RustInd RustByteGate RustTypedReadback CanonicalJson
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem params0 : paramsOkay expectTables.names []=true := by rfl
theorem params1 : paramsOkay expectTables.names [11]=true := by rfl
theorem actual_block_decode : readIndBlock indRows=some expectedBlock := by
  unfold readIndBlock
  rw [actual_raw_tables]
  simp [readIndBlock,actual_raw_tables,indRows,decodeBlock,items,decodeInd,decodeCtor,decodeRec,decodeRule,
    exactObj,fields,getName,getNames,getNat,getBool,getArray,getNats,field?,nat?,bool?,array?,chars,decodeCVal,
    params0,params1,name2,name3,name4,name10,name11,expr0,expr1,expr2,expr21,expr24,expr35,expectedBlock,
    actualInd,actualLeaf,actualNode,actualRec]
#print axioms params0
#print axioms params1
#print axioms actual_block_decode
end IndFixture
