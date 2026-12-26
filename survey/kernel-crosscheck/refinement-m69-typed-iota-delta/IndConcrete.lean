import IndTableProof
import IndExpected
import NameConcrete
namespace IndFixture
open Lean4Lean RustInd RustTypedReadback RustByteGate
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem partTinyInd (pre : Lean.Name) : decodePart pre (.str [84, 105, 110, 121, 73, 110, 100])=some (.str pre "TinyInd") := by
  have hb : (⟨([84, 105, 110, 121, 73, 110, 100].map UInt8.ofNat).toArray⟩ : ByteArray)="TinyInd".toUTF8 := rfl
  apply decode_part_of_string pre _ "TinyInd" hb
  rw [←hb]
  cbv
theorem partTree (pre : Lean.Name) : decodePart pre (.str [84, 114, 101, 101])=some (.str pre "Tree") := by
  have hb : (⟨([84, 114, 101, 101].map UInt8.ofNat).toArray⟩ : ByteArray)="Tree".toUTF8 := rfl
  apply decode_part_of_string pre _ "Tree" hb
  rw [←hb]
  cbv
theorem partleaf (pre : Lean.Name) : decodePart pre (.str [108, 101, 97, 102])=some (.str pre "leaf") := by
  have hb : (⟨([108, 101, 97, 102].map UInt8.ofNat).toArray⟩ : ByteArray)="leaf".toUTF8 := rfl
  apply decode_part_of_string pre _ "leaf" hb
  rw [←hb]
  cbv
theorem partnode (pre : Lean.Name) : decodePart pre (.str [110, 111, 100, 101])=some (.str pre "node") := by
  have hb : (⟨([110, 111, 100, 101].map UInt8.ofNat).toArray⟩ : ByteArray)="node".toUTF8 := rfl
  apply decode_part_of_string pre _ "node" hb
  rw [←hb]
  cbv
theorem partrec (pre : Lean.Name) : decodePart pre (.str [114, 101, 99])=some (.str pre "rec") := by
  have hb : (⟨([114, 101, 99].map UInt8.ofNat).toArray⟩ : ByteArray)="rec".toUTF8 := rfl
  apply decode_part_of_string pre _ "rec" hb
  rw [←hb]
  cbv
theorem partu (pre : Lean.Name) : decodePart pre (.str [117])=some (.str pre "u") := by
  have hb : (⟨([117].map UInt8.ofNat).toArray⟩ : ByteArray)="u".toUTF8 := rfl
  apply decode_part_of_string pre _ "u" hb
  rw [←hb]
  cbv
theorem path2 : decodeName [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]]=some `TinyInd.Tree := by simp [decodeName,decodeNameAux,partTinyInd,partTree]
theorem name2 : indName expectTables 2=some `TinyInd.Tree := by
  change decodeName [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]]=some `TinyInd.Tree
  exact path2
theorem path3 : decodeName [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [108, 101, 97, 102]]=some `TinyInd.Tree.leaf := by simp [decodeName,decodeNameAux,partTinyInd,partTree,partleaf]
theorem name3 : indName expectTables 3=some `TinyInd.Tree.leaf := by
  change decodeName [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [108, 101, 97, 102]]=some `TinyInd.Tree.leaf
  exact path3
theorem path4 : decodeName [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [110, 111, 100, 101]]=some `TinyInd.Tree.node := by simp [decodeName,decodeNameAux,partTinyInd,partTree,partnode]
theorem name4 : indName expectTables 4=some `TinyInd.Tree.node := by
  change decodeName [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [110, 111, 100, 101]]=some `TinyInd.Tree.node
  exact path4
theorem path10 : decodeName [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [114, 101, 99]]=some `TinyInd.Tree.rec := by simp [decodeName,decodeNameAux,partTinyInd,partTree,partrec]
theorem name10 : indName expectTables 10=some `TinyInd.Tree.rec := by
  change decodeName [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [114, 101, 99]]=some `TinyInd.Tree.rec
  exact path10
theorem path11 : decodeName [.str [117]]=some `u := by simp [decodeName,decodeNameAux,partu]
theorem name11 : indName expectTables 11=some `u := by
  change decodeName [.str [117]]=some `u
  exact path11
theorem expr0 : indExpr expectTables [] 0=some actualInd.cval.ty := by
  change toVExpr [] (.sort (.succ .zero))=some actualInd.cval.ty
  simp [toVExpr,path2,path3,path4,path10,path11,RustCheck.translate,actualInd,actualLeaf,actualNode,actualRec]
theorem expr1 : indExpr expectTables [] 1=some actualLeaf.cval.ty := by
  change toVExpr [] (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]] [])=some actualLeaf.cval.ty
  simp [toVExpr,path2,path3,path4,path10,path11,RustCheck.translate,actualInd,actualLeaf,actualNode,actualRec]
theorem expr2 : indExpr expectTables [] 2=some actualNode.cval.ty := by
  change toVExpr [] (.pi [.str [97],.str [95, 64],.str [95, 105, 110, 116, 101, 114, 110, 97, 108],.str [95, 104, 121, 103],.num 0] (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]] []) (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]] []) .default)=some actualNode.cval.ty
  simp [toVExpr,path2,path3,path4,path10,path11,RustCheck.translate,actualInd,actualLeaf,actualNode,actualRec]
theorem expr21 : indExpr expectTables [11] 21=some actualRec.cval.ty := by
  change toVExpr [11] (.pi [.str [109, 111, 116, 105, 118, 101]] (.pi [.str [116]] (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]] []) (.sort (.param 11)) .default) (.pi [.str [108, 101, 97, 102]] (.app (.bvar 0) (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [108, 101, 97, 102]] [])) (.pi [.str [110, 111, 100, 101]] (.pi [.str [97],.str [95, 64],.str [95, 105, 110, 116, 101, 114, 110, 97, 108],.str [95, 104, 121, 103],.num 0] (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]] []) (.pi [.str [97, 95, 105, 104],.str [95, 64],.str [95, 105, 110, 116, 101, 114, 110, 97, 108],.str [95, 104, 121, 103],.num 0] (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [110, 111, 100, 101]] []) (.bvar 1))) .default) .default) (.pi [.str [116]] (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]] []) (.app (.bvar 3) (.bvar 0)) .default) .default) .default) .implicit)=some actualRec.cval.ty
  simp [toVExpr,path2,path3,path4,path10,path11,RustCheck.translate,actualInd,actualLeaf,actualNode,actualRec]
theorem expr24 : indExpr expectTables [11] 24=(actualRec.rules[0]?).map Rule.rhs := by
  change toVExpr [11] (.lam [.str [109, 111, 116, 105, 118, 101]] (.pi [.str [116]] (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]] []) (.sort (.param 11)) .default) (.lam [.str [108, 101, 97, 102]] (.app (.bvar 0) (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [108, 101, 97, 102]] [])) (.lam [.str [110, 111, 100, 101]] (.pi [.str [97],.str [95, 64],.str [95, 105, 110, 116, 101, 114, 110, 97, 108],.str [95, 104, 121, 103],.num 0] (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]] []) (.pi [.str [97, 95, 105, 104],.str [95, 64],.str [95, 105, 110, 116, 101, 114, 110, 97, 108],.str [95, 104, 121, 103],.num 0] (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [110, 111, 100, 101]] []) (.bvar 1))) .default) .default) (.bvar 1) .default) .default) .default)=(actualRec.rules[0]?).map Rule.rhs
  simp [toVExpr,path2,path3,path4,path10,path11,RustCheck.translate,actualRec]
theorem expr35 : indExpr expectTables [11] 35=(actualRec.rules[1]?).map Rule.rhs := by
  change toVExpr [11] (.lam [.str [109, 111, 116, 105, 118, 101]] (.pi [.str [116]] (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]] []) (.sort (.param 11)) .default) (.lam [.str [108, 101, 97, 102]] (.app (.bvar 0) (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [108, 101, 97, 102]] [])) (.lam [.str [110, 111, 100, 101]] (.pi [.str [97],.str [95, 64],.str [95, 105, 110, 116, 101, 114, 110, 97, 108],.str [95, 104, 121, 103],.num 0] (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]] []) (.pi [.str [97, 95, 105, 104],.str [95, 64],.str [95, 105, 110, 116, 101, 114, 110, 97, 108],.str [95, 104, 121, 103],.num 0] (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [110, 111, 100, 101]] []) (.bvar 1))) .default) .default) (.lam [.str [97],.str [95, 64],.str [95, 105, 110, 116, 101, 114, 110, 97, 108],.str [95, 104, 121, 103],.num 0] (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101]] []) (.app (.app (.bvar 1) (.bvar 0)) (.app (.app (.app (.app (.constant [.str [84, 105, 110, 121, 73, 110, 100],.str [84, 114, 101, 101],.str [114, 101, 99]] [(.param 11)]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))) .default) .default) .default) .default)=(actualRec.rules[1]?).map Rule.rhs
  simp [toVExpr,path2,path3,path4,path10,path11,RustCheck.translate,actualRec]
#print axioms partTinyInd
#print axioms partTree
#print axioms partleaf
#print axioms partnode
#print axioms partrec
#print axioms partu
#print axioms path2
#print axioms name2
#print axioms path3
#print axioms name3
#print axioms path4
#print axioms name4
#print axioms path10
#print axioms name10
#print axioms path11
#print axioms name11
#print axioms expr0
#print axioms expr1
#print axioms expr2
#print axioms expr21
#print axioms expr24
#print axioms expr35
end IndFixture
