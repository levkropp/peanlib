import CachePolicy
import ExactConst
import ConstGrammar
namespace RustConst
open RustScope KernelLevels RustLevelFlags SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- The fixed-syntax subset includes punctuation occurring in native diagnostic
format strings. It does not implement general Rust token parsing. -/
def lexAux : List Nat → List Nat → List RustLevelFlags.Tok → Option (List RustLevelFlags.Tok)
  | [],pending,rev => some (RustLevelFlags.flush pending rev).reverse
  | c::cs,pending,rev =>
    if RustWord.isWord c then lexAux cs (c::pending) rev
    else if RustWord.isSpace c then lexAux cs [] (RustLevelFlags.flush pending rev)
    else if c∈[40,41,123,125,44,46,58,59,38,124,61,62,60,45,43,63,91,93,33,34,39,94,42,35] then
      lexAux cs [] ([c]::RustLevelFlags.flush pending rev)
    else none

def lex (bs : List Nat) := lexAux bs [] []
def parse (a b : List Nat) : Bool :=
  match lex a,lex b with
  | some x,some y => decide (x=y)
  | _,_ => false

theorem source_use : parse ExactConst.useRust ConstGrammar.useRust=true := by rfl
theorem source_restricted : parse ExactConst.restrictedRust ConstGrammar.restrictedRust=true := by rfl
theorem source_unsafe : parse ExactConst.unsafeRust ConstGrammar.unsafeRust=true := by rfl
theorem source_const_type : parse ExactConst.constTypeRust ConstGrammar.constTypeRust=true := by rfl

inductive Safety where | safeMode | partialMode | unsafeMode
deriving DecidableEq, Repr

inductive Kind where
  | axiomDecl (u : Bool)
  | defn (s : Safety)
  | thm
  | opaqueDecl (u : Bool)
  | quot
  | induct (u : Bool)
  | ctor (u : Bool)
  | recDecl (u : Bool)
deriving DecidableEq, Repr

def Kind.unsafeFlag : Kind→Bool
  | .axiomDecl u | .opaqueDecl u | .induct u | .ctor u | .recDecl u => u
  | .defn s => decide (s=.unsafeMode)
  | .thm | .quot => false

def Kind.partialFlag : Kind→Bool
  | .defn s => decide (s=.partialMode)
  | _ => false

structure Decl where
  kind : Kind
  params : List Nat
  typeId : Nat
deriving DecidableEq

abbrev Environment := Nat→Option Decl

/-- Exact successful path of restricted_use's two rejection guards. Numerical
mode_uses is a cache/accounting statistic and not a typing judgment. -/
def restricted (mode : Safety) (k : Kind) : Bool :=
  !(k.unsafeFlag && decide (mode≠.unsafeMode)) && !(k.partialFlag && decide (mode=.safeMode))

theorem restricted_sound (m : Safety) (k : Kind) (h : restricted m k=true) :
    (k.unsafeFlag=true→m=.unsafeMode) ∧ (k.partialFlag=true→m≠.safeMode) := by
  cases m <;> cases k <;> simp_all [restricted,Kind.unsafeFlag,Kind.partialFlag]
  all_goals try rename_i s
  all_goals try cases s <;> simp_all

def acceptSafety (m : Safety) (block : List Nat) (k : Kind) : Bool :=
  if k.unsafeFlag || k.partialFlag || !block.isEmpty then restricted m k else true

theorem safety_sound (m : Safety) (block : List Nat) (k : Kind)
    (h : acceptSafety m block k=true) :
    (k.unsafeFlag=true→m=.unsafeMode) ∧ (k.partialFlag=true→m≠.safeMode) := by
  unfold acceptSafety at h
  split at h
  · exact restricted_sound _ _ h
  · rename_i hh
    have pp : (k.unsafeFlag=false ∧ k.partialFlag=false) ∧ block=[] := by simpa using hh
    have p := pp.1
    simp [p]

/-- Read checked level IDs and require exact semantic agreement with the published
list row. The native physical list ID to its raw vector mapping remains separate. -/
def args (db : Db) (ls : Nat) (ids : List Nat) : Option LevelListRow :=
  match TableLookup db.lists ls,resolveList db.levels ids with
  | some row,some rows => if row.trees=rows.map LevelRow.tree then some row else none
  | _,_ => none

theorem args_exact (db : Db) (ls : Nat) (ids : List Nat) (row : LevelListRow)
    (h : args db ls ids=some row) :
    TableLookup db.lists ls=some row ∧ ∃ rs,resolveList db.levels ids=some rs ∧ row.trees=rs.map LevelRow.tree := by
  unfold args at h
  split at h
  · rename_i l r hl hr
    split at h
    · cases h
      exact ⟨hl,⟨r,hr,by assumption⟩⟩
    · cases h
  · cases h

theorem resolve_length (st : SparseTable LevelRow) (ids : List Nat) (rows : List LevelRow)
    (h : resolveList st ids=some rows) : rows.length=ids.length := by
  induction ids generalizing rows with
  | nil => simp [resolveList] at h; subst rows; rfl
  | cons i is ih =>
    simp [resolveList,Option.bind_eq_some_iff] at h
    obtain ⟨r,hr,rs,hs,he⟩ := h
    subst rows
    simp [ih rs hs]

theorem resolve_member (st : SparseTable LevelRow) (ids : List Nat) (rows : List LevelRow)
    (h : resolveList st ids=some rows) (r : LevelRow) (hm : r∈rows) :
    ∃ id∈ids,TableLookup st id=some r := by
  induction ids generalizing rows with
  | nil => simp [resolveList] at h; subst rows; cases hm
  | cons i is ih =>
    simp [resolveList,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,rs,hs,he⟩ := h
    subst rows
    simp at hm
    rcases hm with rfl|hm
    · exact ⟨i,by simp,hx⟩
    · obtain ⟨j,hj,hr⟩ := ih rs hs hm
      exact ⟨j,by simp [hj],hr⟩

def use (env : Environment) (db : Db) (m : Memo) (declMode : Safety) (block : List Nat)
    (paramsId c ls : Nat) (ids : List Nat) (inferOnly : Bool) : Option Memo := do
  if !(parse ExactConst.useRust ConstGrammar.useRust &&
    parse ExactConst.restrictedRust ConstGrammar.restrictedRust &&
    parse ExactConst.unsafeRust ConstGrammar.unsafeRust) then none else
  let d ← env c
  let values ← args db ls ids
  if d.params.length≠values.trees.length then none else
  if inferOnly then some m else
  if acceptSafety declMode block d.kind then perform db m (ids.map fun i => (paramsId,i)) else none

theorem use_sound (env : Environment) (db : Db) (m next : Memo) (declMode : Safety) (block : List Nat)
    (paramsId c ls : Nat) (ids : List Nat) (v : db.valid) (hm : MemoValid db m)
    (h : use env db m declMode block paramsId c ls ids false=some next) :
    ∃ d values,env c=some d ∧ TableLookup db.lists ls=some values ∧
      d.params.length=values.trees.length ∧ values.trees.length=ids.length ∧
      (d.kind.unsafeFlag=true→declMode=.unsafeMode) ∧ (d.kind.partialFlag=true→declMode≠.safeMode) ∧
      MemoValid db next ∧ ∀ i∈ids,Scoped db (paramsId,i) := by
  simp only [use,source_use,source_restricted,source_unsafe] at h
  change ((env c).bind fun d => (args db ls ids).bind fun values =>
    if d.params.length≠values.trees.length then none else
    if acceptSafety declMode block d.kind then perform db m (ids.map fun i=>(paramsId,i)) else none)=some next at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨d,hd,hh⟩ := h
  rw [Option.bind_eq_some_iff] at hh
  obtain ⟨values,hv,hh⟩ := hh
  split at hh
  · cases hh
  · rename_i arity
    split at hh
    · rename_i safe
      have hsafe := safety_sound _ _ _ safe
      have hperf := perform_preserves _ _ _ _ v.1 hm hh
      obtain ⟨vl,rs,hrs,he⟩ := args_exact _ _ _ _ hv
      refine ⟨d,values,hd,vl,by simpa using arity,?_,hsafe.1,hsafe.2,hperf.1,?_⟩
      · rw [he,List.length_map,resolve_length _ _ _ hrs]
      · intro i hi; exact hperf.2 _ (by simpa using hi)
    · cases hh

#print axioms source_use
#print axioms source_restricted
#print axioms source_unsafe
#print axioms source_const_type
#print axioms restricted_sound
#print axioms safety_sound
#print axioms args_exact
#print axioms resolve_length
#print axioms resolve_member
#print axioms use_sound
end RustConst
