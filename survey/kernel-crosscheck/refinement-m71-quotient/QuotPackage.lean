import QuotFixtureProof
import DecodeBlock
namespace RustQuot
open RustInd RustByteGate CanonicalJson RustTypedReadback RustLevelFlags SleanMetadata Lean4Lean RustApp RestrictedDependent QuotFixture
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

structure QDecl where
  kind : QKind
  name : Name
  params : List Name
  ty : VExpr
deriving DecidableEq

def expectedQuot : QKind→QDecl
  | .type=>⟨.type,`Quot,[`u],quotType⟩
  | .ctor=>⟨.ctor,`Quot.mk,[`u],quotCtorType⟩
  | .lift=>⟨.lift,`Quot.lift,[`u,`v],quotLiftType⟩
  | .ind=>⟨.ind,`Quot.ind,[`u],quotIndType⟩

def requiredQuot : QKind→List QKind
  | .type=>[]
  | .ctor | .lift=>[.type]
  | .ind=>[.type,.ctor]

def sourceCheckQuot (before : List QDecl) (q : QDecl) : Bool :=
  parseApp ExactQuot.checkQuotRust QuotGrammar.checkQuotRust &&
    decide (q=expectedQuot q.kind ∧ q.name∉before.map QDecl.name ∧
      ∀ k∈requiredQuot q.kind,expectedQuot k∈before)

theorem source_checked_quot_meta (before : List QDecl) (q : QDecl)
    (h : sourceCheckQuot before q=true) :
    q=expectedQuot q.kind ∧ q.name∉before.map QDecl.name ∧
      ∀ k∈requiredQuot q.kind,expectedQuot k∈before := by
  simpa [sourceCheckQuot,source_quot_check] using h

def checkQuotSequence (before : List QDecl) : List QDecl→Option (List QDecl)
  | []=>some before
  | q::qs=>if sourceCheckQuot before q then checkQuotSequence (before++[q]) qs else none

theorem checked_quot_sequence_exact (before after qs : List QDecl)
    (hb : ∀ q∈before,q=expectedQuot q.kind)
    (h : checkQuotSequence before qs=some after) : ∀ q∈after,q=expectedQuot q.kind := by
  induction qs generalizing before with
  | nil=>cases h;exact hb
  | cons q qs ih=>
    unfold checkQuotSequence at h
    split at h
    · rename_i hc
      apply ih _ ?_ h
      intro x hx
      simp [List.mem_append] at hx
      rcases hx with hx|hx
      · exact hb _ hx
      · subst x;exact (source_checked_quot_meta _ _ hc).1
    · cases h

def package : List QDecl := [expectedQuot .type,expectedQuot .ctor,expectedQuot .lift,expectedQuot .ind]
theorem actual_package_check : checkQuotSequence [] package=some package := by
  unfold checkQuotSequence package sourceCheckQuot
  simp only [source_quot_check,Bool.true_and]
  decide

theorem premature_ind_reject : checkQuotSequence [] [expectedQuot .type,expectedQuot .ind]=none := by
  simp only [checkQuotSequence,sourceCheckQuot,source_quot_check,Bool.true_and]
  decide
theorem duplicate_quot_reject : checkQuotSequence [] [expectedQuot .type,expectedQuot .type]=none := by
  simp only [checkQuotSequence,sourceCheckQuot,source_quot_check,Bool.true_and]
  decide
theorem wrong_universe_name_reject :
    checkQuotSequence [] [expectedQuot .type,{expectedQuot .ctor with params:=[`v]}]=none := by
  simp only [checkQuotSequence,sourceCheckQuot,source_quot_check,Bool.true_and]
  decide

def rowKind : QuotKind→QKind
  | .type=>.type | .ctor=>.ctor | .lift=>.lift | .ind=>.ind
def quotEntry (row : WRow) : Option (Nat×Nat×List Nat×QKind) :=
  match row with | .quot n t ls k=>some (n,t,ls,rowKind k) | _=>none

theorem actual_quot_metadata :
    quotRows.filterMap quotEntry=[(15,43,[11],.type),(17,49,[11],.ctor),(18,69,[11,19],.lift),(23,86,[11],.ind)] := by rfl

def packageTable : IndTables := ⟨quotNames,raw121⟩
def decodeQ (t : IndTables) (x : Nat×Nat×List Nat×QKind) : Option QDecl := do
  let (n,id,ps,k):=x
  let name ← indName t n
  let params ← ps.mapM (indName t)
  let ty ← indExpr t ps id
  some ⟨k,name,params,ty⟩

-- Exact stock raw NameId bindings, proved only for the actual authenticated rows.
theorem partU (pre : Lean.Name) : decodePart pre (.str [117])=some (.str pre "u") := by
  have hb : (⟨([117].map UInt8.ofNat).toArray⟩:ByteArray)="u".toUTF8 := rfl
  apply decode_part_of_string pre _ "u" hb;rw [←hb];cbv
theorem partV (pre : Lean.Name) : decodePart pre (.str [118])=some (.str pre "v") := by
  have hb : (⟨([118].map UInt8.ofNat).toArray⟩:ByteArray)="v".toUTF8 := rfl
  apply decode_part_of_string pre _ "v" hb;rw [←hb];cbv
theorem partLift (pre : Lean.Name) : decodePart pre (.str [108,105,102,116])=some (.str pre "lift") := by
  have hb : (⟨([108,105,102,116].map UInt8.ofNat).toArray⟩:ByteArray)="lift".toUTF8 := rfl
  apply decode_part_of_string pre _ "lift" hb;rw [←hb];cbv
theorem partInd (pre : Lean.Name) : decodePart pre (.str [105,110,100])=some (.str pre "ind") := by
  have hb : (⟨([105,110,100].map UInt8.ofNat).toArray⟩:ByteArray)="ind".toUTF8 := rfl
  apply decode_part_of_string pre _ "ind" hb;rw [←hb];cbv

theorem nameU : indName packageTable 11=some `u := by
  change decodeName [.str [117]]=some `u
  simp [decodeName,decodeNameAux,partU]
theorem nameV : indName packageTable 19=some `v := by
  change decodeName [.str [118]]=some `v
  simp [decodeName,decodeNameAux,partV]
theorem nameQ : indName packageTable 15=some `Quot := by
  change decodeName [.str [81,117,111,116]]=some `Quot
  simp [decodeName,decodeNameAux,quot_part]
theorem nameMk : indName packageTable 17=some `Quot.mk := by
  change decodeName [.str [81,117,111,116],.str [109,107]]=some `Quot.mk
  simp [decodeName,decodeNameAux,quot_part,mk_part]
theorem nameLift : indName packageTable 18=some `Quot.lift := by
  change decodeName [.str [81,117,111,116],.str [108,105,102,116]]=some `Quot.lift
  simp [decodeName,decodeNameAux,quot_part,partLift]
theorem nameInd : indName packageTable 23=some `Quot.ind := by
  change decodeName [.str [81,117,111,116],.str [105,110,100]]=some `Quot.ind
  simp [decodeName,decodeNameAux,quot_part,partInd]

theorem actualQType : indExpr packageTable [11] 43=some quotType := by exact quot_read_type
theorem actualCtorType : indExpr packageTable [11] 49=some quotCtorType := by exact ctor_read_type
theorem actualLiftType : indExpr packageTable [11,19] 69=some quotLiftType := by exact lift_read_type
theorem actualIndType : indExpr packageTable [11] 86=some quotIndType := by exact ind_read_type

theorem actual_quot_package_decoded :
    (quotRows.filterMap quotEntry).mapM (decodeQ packageTable)=some package := by
  rw [actual_quot_metadata]
  simp [decodeQ,nameQ,nameMk,nameLift,nameInd,nameU,nameV,actualQType,actualCtorType,actualLiftType,actualIndType,package,expectedQuot]

#print axioms source_checked_quot_meta
#print axioms checked_quot_sequence_exact
#print axioms actual_package_check
#print axioms premature_ind_reject
#print axioms duplicate_quot_reject
#print axioms wrong_universe_name_reject
#print axioms actual_quot_metadata
#print axioms actual_quot_package_decoded
end RustQuot
