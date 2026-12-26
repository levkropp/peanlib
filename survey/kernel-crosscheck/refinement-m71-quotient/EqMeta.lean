import QuotPackage
namespace RustQuot
open RustInd RustByteGate CanonicalJson RustTypedReadback SleanMetadata RustLevelFlags Lean4Lean RustApp RestrictedDependent QuotFixture
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def eqMeta : IndVal := ⟨⟨`Eq,[`u_1],eqType⟩,2,1,[`Eq],[`Eq.refl],0,false,false,false⟩
def reflMeta : CtorVal := ⟨⟨`Eq.refl,[`u_1],eqReflType⟩,`Eq,0,2,0,false⟩

/-- Eq initialization checks name, one universe, singleton constructor list,
and exact generated Eq and constructor types. Model uses exact expected
metadata stronger than source, and never installs an invented arbitrary Eq
inductive. The actual Eq block separately stock-authenticated. No Eq.rec
or general indexed inductive formation proof is inferred. -/
def eqReady (eq : IndVal) (refl : CtorVal) : Bool :=
  decide (eq=eqMeta ∧ refl=reflMeta)

theorem eq_ready_sound (eq : IndVal) (refl : CtorVal) (h : eqReady eq refl=true) :
    eq.cval.name=`Eq ∧ eq.cval.lparams.length=1 ∧ eq.ctors=[refl.cval.name] ∧
    eq.cval.ty=eqType ∧ refl.cval.lparams.length=1 ∧ refl.cval.ty=eqReflType := by
  simp [eqReady] at h
  obtain ⟨rfl,rfl⟩ := h
  simp [eqMeta,reflMeta]

def eqParts (row : WRow) : Option (List JVal × List JVal) :=
  match row with | .inductiveR cs _ ts=>some (items ts,items cs) | _=>none

def eqHead (t : IndTables) (rows : List WRow) : Option (IndVal×CtorVal) := do
  let [([eq],[refl])] := rows.filterMap eqParts | none
  pure (←decodeInd t eq,←decodeCtor t refl)

theorem partRefl (pre : Lean.Name) : decodePart pre (.str [114,101,102,108])=some (.str pre "refl") := by
  have hb : (⟨([114,101,102,108].map UInt8.ofNat).toArray⟩:ByteArray)="refl".toUTF8 := rfl
  apply decode_part_of_string pre _ "refl" hb;rw [←hb];cbv
theorem partU1 (pre : Lean.Name) : decodePart pre (.str [117,95,49])=some (.str pre "u_1") := by
  have hb : (⟨([117,95,49].map UInt8.ofNat).toArray⟩:ByteArray)="u_1".toUTF8 := rfl
  apply decode_part_of_string pre _ "u_1" hb;rw [←hb];cbv
theorem nameEq : indName packageTable 1=some `Eq := by
  change decodeName [.str [69,113]]=some `Eq
  simp [decodeName,decodeNameAux,eq_part]
theorem nameRefl : indName packageTable 9=some `Eq.refl := by
  change decodeName [.str [69,113],.str [114,101,102,108]]=some `Eq.refl
  simp [decodeName,decodeNameAux,eq_part,partRefl]
theorem nameU1 : indName packageTable 2=some `u_1 := by
  change decodeName [.str [117,95,49]]=some `u_1
  simp [decodeName,decodeNameAux,partU1]
theorem actualEqType : indExpr packageTable [2] 6=some eqType := by exact eq_read_type
theorem actualReflType : indExpr packageTable [2] 12=some eqReflType := by exact refl_read_type

def eqObj : JVal := (.obj (JFields.cons [97, 108, 108] (.arr (JItems.cons (.num 1) JItems.nil)) (JFields.cons [99, 116, 111, 114, 115] (.arr (JItems.cons (.num 9) JItems.nil)) (JFields.cons [105, 115, 82, 101, 99] (.bool false) (JFields.cons [105, 115, 82, 101, 102, 108, 101, 120, 105, 118, 101] (.bool false) (JFields.cons [105, 115, 85, 110, 115, 97, 102, 101] (.bool false) (JFields.cons [108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115] (.arr (JItems.cons (.num 2) JItems.nil)) (JFields.cons [110, 97, 109, 101] (.num 1) (JFields.cons [110, 117, 109, 73, 110, 100, 105, 99, 101, 115] (.num 1) (JFields.cons [110, 117, 109, 78, 101, 115, 116, 101, 100] (.num 0) (JFields.cons [110, 117, 109, 80, 97, 114, 97, 109, 115] (.num 2) (JFields.cons [116, 121, 112, 101] (.num 6) JFields.nil))))))))))))
def reflObj : JVal := (.obj (JFields.cons [99, 105, 100, 120] (.num 0) (JFields.cons [105, 110, 100, 117, 99, 116] (.num 1) (JFields.cons [105, 115, 85, 110, 115, 97, 102, 101] (.bool false) (JFields.cons [108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115] (.arr (JItems.cons (.num 2) JItems.nil)) (JFields.cons [110, 97, 109, 101] (.num 9) (JFields.cons [110, 117, 109, 70, 105, 101, 108, 100, 115] (.num 0) (JFields.cons [110, 117, 109, 80, 97, 114, 97, 109, 115] (.num 2) (JFields.cons [116, 121, 112, 101] (.num 12) JFields.nil)))))))))

theorem actual_eq_head_shape : quotRows.filterMap eqParts=[([eqObj],[reflObj])] := by rfl

theorem actual_eq_name_params : paramsOkay packageTable.names [2]=true := by decide

theorem actual_eq_meta : decodeInd packageTable eqObj=some eqMeta := by
  unfold decodeInd decodeCVal
  simp [eqObj,exactObj,fields,getNat,getNats,getArray,getBool,getNames,getName,
    field?,nat?,bool?,array?,items,chars,actual_eq_name_params,nameEq,nameRefl,nameU1,
    actualEqType,eqMeta]

theorem actual_refl_meta : decodeCtor packageTable reflObj=some reflMeta := by
  unfold decodeCtor decodeCVal
  simp [reflObj,exactObj,fields,getNat,getNats,getArray,getBool,getNames,getName,
    field?,nat?,bool?,array?,items,chars,actual_eq_name_params,nameEq,nameRefl,nameU1,
    actualReflType,reflMeta]

theorem actual_eq_head : eqHead packageTable quotRows=some (eqMeta,reflMeta) := by
  unfold eqHead
  rw [actual_eq_head_shape]
  change ((decodeInd packageTable eqObj).bind fun eq=>(decodeCtor packageTable reflObj).bind fun refl=>some (eq,refl))=some (eqMeta,reflMeta)
  rw [actual_eq_meta,actual_refl_meta]
  rfl

theorem actual_eq_ready : eqReady eqMeta reflMeta=true := by decide

#print axioms eq_ready_sound
#print axioms actual_eq_head_shape
#print axioms actual_eq_meta
#print axioms actual_refl_meta
#print axioms actual_eq_head
#print axioms actual_eq_ready
end RustQuot
