import QuotTableProof
namespace RustQuot
open RustByteGate CanonicalJson RustTypedReadback RustLevelFlags SleanMetadata Lean4Lean RustCheck QuotFixture
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def readQuotRaw (rows : List WRow) (i : Nat) : Option RawExpr :=
  (nameTable 26 rows).bind fun names=>
  (replayLevels (List.replicate 4 none) (levelEntries rows)).bind fun levels=>
  (readRaw names levels raw0 rows).bind fun table=>TableLookup table i

theorem read_quot_raw_generic (rows : List WRow) (names : NameTable) (levels : SparseTable LevelRow)
    (raw : RawTable) (i : Nat) (hn : nameTable 26 rows=some names)
    (hl : replayLevels (List.replicate 4 none) (levelEntries rows)=some levels)
    (hr : readRaw names levels raw0 rows=some raw) :
    readQuotRaw rows i=TableLookup raw i := by
  unfold readQuotRaw
  rw [hn]
  change ((replayLevels (List.replicate 4 none) (levelEntries rows)).bind fun levels=>
    (readRaw names levels raw0 rows).bind fun table=>TableLookup table i)=TableLookup raw i
  rw [hl]
  change ((readRaw names levels raw0 rows).bind fun table=>TableLookup table i)=TableLookup raw i
  rw [hr]
  rfl

theorem read_quot_raw_exact (i : Nat) :
    readQuotRaw quotRows i=TableLookup raw121 i :=
  read_quot_raw_generic quotRows quotNames quotLevels raw121 i actual_quot_names actual_quot_levels actual_quot_raw

theorem eq_exact_raw : readQuotRaw quotRows 6=some eqRaw := by
  rw [read_quot_raw_exact]
  rfl
theorem refl_exact_raw : readQuotRaw quotRows 12=some reflRaw := by
  rw [read_quot_raw_exact]
  rfl
theorem quot_exact_raw : readQuotRaw quotRows 43=some quotRaw := by
  rw [read_quot_raw_exact]
  rfl
theorem ctor_exact_raw : readQuotRaw quotRows 49=some ctorRaw := by
  rw [read_quot_raw_exact]
  rfl
theorem lift_exact_raw : readQuotRaw quotRows 69=some liftRaw := by
  rw [read_quot_raw_exact]
  rfl
theorem ind_exact_raw : readQuotRaw quotRows 86=some indRaw := by
  rw [read_quot_raw_exact]
  rfl

theorem eq_part (pre : Lean.Name) : decodePart pre (.str [69,113])=some (.str pre "Eq") := by
  have hb : (⟨([69,113].map UInt8.ofNat).toArray⟩:ByteArray)="Eq".toUTF8 := rfl
  apply decode_part_of_string pre _ "Eq" hb
  rw [←hb];cbv
theorem quot_part (pre : Lean.Name) : decodePart pre (.str [81,117,111,116])=some (.str pre "Quot") := by
  have hb : (⟨([81,117,111,116].map UInt8.ofNat).toArray⟩:ByteArray)="Quot".toUTF8 := rfl
  apply decode_part_of_string pre _ "Quot" hb
  rw [←hb];cbv
theorem mk_part (pre : Lean.Name) : decodePart pre (.str [109,107])=some (.str pre "mk") := by
  have hb : (⟨([109,107].map UInt8.ofNat).toArray⟩:ByteArray)="mk".toUTF8 := rfl
  apply decode_part_of_string pre _ "mk" hb
  rw [←hb];cbv

theorem eq_read_type : toVExpr [2] eqRaw=some eqType := by rfl
theorem refl_read_type : toVExpr [2] reflRaw=some eqReflType := by
  simp [reflRaw,toVExpr,decodeName,decodeNameAux,eq_part,eqReflType,su,u,pi,b,RustApp.apps,translate]
theorem quot_read_type : toVExpr [11] quotRaw=some quotType := by rfl
theorem ctor_read_type : toVExpr [11] ctorRaw=some quotCtorType := by
  simp [ctorRaw,toVExpr,decodeName,decodeNameAux,quot_part,quotCtorType,relTy,su,u,prop,pi,b,RustApp.apps,translate]
theorem param_u_exact : List.findIdx? (fun x=>x==11) [11,19]=some 0 := by decide
theorem param_v_exact : List.findIdx? (fun x=>x==19) [11,19]=some 1 := by decide
theorem lift_read_type : toVExpr [11,19] liftRaw=some quotLiftType := by
  simp [liftRaw,toVExpr,decodeName,decodeNameAux,quot_part,eq_part,quotLiftType,relTy,su,sv,u,v,
    prop,pi,b,RustApp.apps,translate,param_u_exact,param_v_exact,liftFunType,sanityType]
theorem ind_read_type : toVExpr [11] indRaw=some quotIndType := by
  simp [indRaw,toVExpr,decodeName,decodeNameAux,quot_part,mk_part,quotIndType,relTy,su,u,
    prop,pi,b,RustApp.apps,translate,indMotive,indMinor]

#print axioms read_quot_raw_exact
#print axioms eq_exact_raw
#print axioms refl_exact_raw
#print axioms quot_exact_raw
#print axioms ctor_exact_raw
#print axioms lift_exact_raw
#print axioms ind_exact_raw
#print axioms eq_read_type
#print axioms refl_read_type
#print axioms quot_read_type
#print axioms ctor_read_type
#print axioms lift_read_type
#print axioms ind_read_type
end RustQuot
