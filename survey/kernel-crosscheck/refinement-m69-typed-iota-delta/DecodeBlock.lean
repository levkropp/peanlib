import BlockMeta
import RawReadback
namespace RustInd
open Lean4Lean RustTypedReadback RustByteGate CanonicalJson SleanMetadata RustLevelFlags
set_option maxHeartbeats 8000000

def chars (s : String) : List Nat := s.toList.map Char.toNat
def fields : JFields→List (List Nat × JVal)
  | .nil=>[]
  | .cons k v fs=>(k,v)::fields fs
def items : JItems→List JVal
  | .nil=>[]
  | .cons v vs=>v::items vs

def exactObj (o : JVal) (keys : List String) : Option (List (List Nat × JVal)) :=
  match o with
  | .obj fs=>
    let xs:=fields fs
    if xs.map Prod.fst=keys.map chars then some xs else none
  | _=>none

abbrev Fields := List (List Nat × JVal)
def field? (fs : Fields) (s : String) : Option JVal :=
  (fs.find? (fun f=>f.1==chars s)).map Prod.snd
def nat? : JVal→Option Nat
  | .num n=>some n
  | _=>none
def bool? : JVal→Option Bool
  | .bool b=>some b
  | _=>none
def array? : JVal→Option (List JVal)
  | .arr xs=>some (items xs)
  | _=>none
def getNat (fs : Fields) (key : String) : Option Nat := (field? fs key).bind nat?
def getBool (fs : Fields) (key : String) : Option Bool := (field? fs key).bind bool?
def getArray (fs : Fields) (key : String) : Option (List JVal) := (field? fs key).bind array?
def getNats (fs : Fields) (key : String) : Option (List Nat) := (getArray fs key).bind (·.mapM nat?)

structure IndTables where
  names : NameTable
  raw : RawTable

def readIndTables (rows : List WRow) : Option IndTables := do
  let cap:=rows.length+1
  let names ← nameTable cap rows
  let arena ← combinedReplay (completeHoles cap cap cap) (projectRows rows)
  let table ← readRaw names arena.tables.levels (List.replicate cap none) rows
  some ⟨names,table⟩

def indName (t : IndTables) (id : Nat) : Option Name := (TableLookup t.names id).bind decodeName
def indExpr (t : IndTables) (ps : List Nat) (id : Nat) : Option VExpr := (TableLookup t.raw id).bind (toVExpr ps)

def getName (t : IndTables) (fs : Fields) (key : String) : Option Name := (getNat fs key).bind (indName t)
def getNames (t : IndTables) (fs : Fields) (key : String) : Option (List Name) := (getNats fs key).bind (·.mapM (indName t))

def decodeCVal (t : IndTables) (fs : Fields) : Option (CVal × List Nat) := do
  let ps ← getNats fs "levelParams"
  if !(paramsOkay t.names ps) then none else
  let name ← getName t fs "name"
  let ls ← ps.mapM (indName t)
  let id ← getNat fs "type"
  let ty ← indExpr t ps id
  pure (⟨name,ls,ty⟩,ps)

def decodeInd (t : IndTables) (o : JVal) : Option IndVal := do
  let fs ← exactObj o ["all","ctors","isRec","isReflexive","isUnsafe","levelParams","name","numIndices","numNested","numParams","type"]
  let (c,_) ← decodeCVal t fs
  let all ← getNames t fs "all"
  let ctors ← getNames t fs "ctors"
  let isRec ← getBool fs "isRec"
  let reflexive ← getBool fs "isReflexive"
  let unsafeFlag ← getBool fs "isUnsafe"
  let nidx ← getNat fs "numIndices"
  let nested ← getNat fs "numNested"
  let nparam ← getNat fs "numParams"
  pure ⟨c,nparam,nidx,all,ctors,nested,isRec,unsafeFlag,reflexive⟩

def decodeCtor (t : IndTables) (o : JVal) : Option CtorVal := do
  let fs ← exactObj o ["cidx","induct","isUnsafe","levelParams","name","numFields","numParams","type"]
  let (c,_) ← decodeCVal t fs
  let induct ← getName t fs "induct"
  let idx ← getNat fs "cidx"
  let unsafeFlag ← getBool fs "isUnsafe"
  let nfields ← getNat fs "numFields"
  let nparams ← getNat fs "numParams"
  pure ⟨c,induct,idx,nparams,nfields,unsafeFlag⟩

def decodeRule (t : IndTables) (ps : List Nat) (o : JVal) : Option Rule := do
  let fs ← exactObj o ["ctor","nfields","rhs"]
  let ctor ← getName t fs "ctor"
  let nfields ← getNat fs "nfields"
  let id ← getNat fs "rhs"
  let rhs ← indExpr t ps id
  pure ⟨ctor,nfields,rhs⟩

def decodeRec (t : IndTables) (o : JVal) : Option RecVal := do
  let fs ← exactObj o ["all","isUnsafe","k","levelParams","name","numIndices","numMinors","numMotives","numParams","rules","type"]
  let (c,ps) ← decodeCVal t fs
  let all ← getNames t fs "all"
  let k ← getBool fs "k"
  let unsafeFlag ← getBool fs "isUnsafe"
  let nidx ← getNat fs "numIndices"
  let nminor ← getNat fs "numMinors"
  let nmotive ← getNat fs "numMotives"
  let nparam ← getNat fs "numParams"
  let rules ← (← getArray fs "rules").mapM (decodeRule t ps)
  pure ⟨c,all,nparam,nidx,nmotive,nminor,k,unsafeFlag,rules⟩

structure IndBlock where
  types : List IndVal
  ctors : List CtorVal
  recs : List RecVal
deriving DecidableEq

def decodeBlock (t : IndTables) (row : WRow) : Option IndBlock :=
  match row with
  | .inductiveR cs rs ts=>do
    pure ⟨←(items ts).mapM (decodeInd t),←(items cs).mapM (decodeCtor t),←(items rs).mapM (decodeRec t)⟩
  | _=>none

def readIndBlock (rows : List WRow) : Option IndBlock := do
  let t ← readIndTables rows
  let r ← rows.getLast?
  decodeBlock t r

/-- Metadata object envelope rejects unexpected, duplicate or differently
ordered keys, before reading typed fields. -/
theorem exact_obj_keys (o : JVal) (keys : List String) (fs : Fields)
    (h : exactObj o keys=some fs) : fs.map Prod.fst=keys.map chars := by
  cases o <;> simp [exactObj] at h
  rw [←h.2]
  exact h.1

theorem ind_expr_exact (t : IndTables) (ps : List Nat) (id : Nat) (e : VExpr)
    (h : indExpr t ps id=some e) :
    ∃ raw,TableLookup t.raw id=some raw ∧ toVExpr ps raw=some e := by
  exact Option.bind_eq_some_iff.mp h

#print axioms exact_obj_keys
#print axioms ind_expr_exact
end RustInd
