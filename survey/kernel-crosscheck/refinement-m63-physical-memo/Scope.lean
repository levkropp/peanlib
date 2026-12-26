import LevelTables
import ExactScope

namespace RustScope
open KernelLevels RustLevelFlags SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- This narrow grammar recognizes just the pinned source's full token sequences,
not arbitrary Rust. The token operations are independently given semantics below.
Source bytes are separately pinned to the complete Rust spans. -/
inductive ScopeProgram where | undefParam | checkLevel | beginDecl | mix
deriving DecidableEq, Repr

def lexAux : List Nat → List Nat → List RustLevelFlags.Tok → Option (List RustLevelFlags.Tok)
  | [],pending,rev => some (RustLevelFlags.flush pending rev).reverse
  | c::cs,pending,rev =>
    if RustWord.isWord c then lexAux cs (c::pending) rev
    else if RustWord.isSpace c then lexAux cs [] (RustLevelFlags.flush pending rev)
    else if c∈[40,41,123,125,44,46,58,59,38,124,61,62,60,45,43,63,91,93,33,34,39,94,42] then
      lexAux cs [] ([c]::RustLevelFlags.flush pending rev)
    else none

def lex (s : List Nat) := lexAux s [] []
def grammar : ScopeProgram → List Nat
  | .undefParam => [102, 110, 32, 117, 110, 100, 101, 102, 95, 112, 97, 114, 97, 109, 40, 38, 115, 101, 108, 102, 44, 32, 108, 58, 32, 76, 101, 118, 101, 108, 73, 100, 44, 32, 112, 115, 58, 32, 38, 91, 78, 97, 109, 101, 73, 100, 93, 41, 32, 45, 62, 32, 79, 112, 116, 105, 111, 110, 60, 78, 97, 109, 101, 73, 100, 62, 32, 123, 32, 108, 101, 116, 32, 110, 32, 61, 32, 115, 101, 108, 102, 46, 108, 101, 118, 101, 108, 40, 108, 41, 59, 32, 105, 102, 32, 33, 110, 46, 104, 97, 115, 95, 112, 97, 114, 97, 109, 40, 41, 32, 123, 32, 114, 101, 116, 117, 114, 110, 32, 78, 111, 110, 101, 59, 32, 125, 32, 109, 97, 116, 99, 104, 32, 110, 46, 118, 105, 101, 119, 40, 41, 32, 123, 32, 76, 101, 118, 101, 108, 86, 105, 101, 119, 58, 58, 80, 97, 114, 97, 109, 40, 112, 41, 32, 61, 62, 32, 123, 32, 105, 102, 32, 112, 115, 46, 99, 111, 110, 116, 97, 105, 110, 115, 40, 38, 112, 41, 32, 123, 32, 78, 111, 110, 101, 32, 125, 32, 101, 108, 115, 101, 32, 123, 32, 83, 111, 109, 101, 40, 112, 41, 32, 125, 32, 125, 32, 76, 101, 118, 101, 108, 86, 105, 101, 119, 58, 58, 83, 117, 99, 99, 40, 97, 41, 32, 61, 62, 32, 115, 101, 108, 102, 46, 117, 110, 100, 101, 102, 95, 112, 97, 114, 97, 109, 40, 97, 44, 32, 112, 115, 41, 44, 32, 76, 101, 118, 101, 108, 86, 105, 101, 119, 58, 58, 77, 97, 120, 40, 97, 44, 32, 98, 41, 32, 124, 32, 76, 101, 118, 101, 108, 86, 105, 101, 119, 58, 58, 73, 77, 97, 120, 40, 97, 44, 32, 98, 41, 32, 61, 62, 32, 123, 32, 115, 101, 108, 102, 46, 117, 110, 100, 101, 102, 95, 112, 97, 114, 97, 109, 40, 97, 44, 32, 112, 115, 41, 46, 111, 114, 95, 101, 108, 115, 101, 40, 124, 124, 32, 115, 101, 108, 102, 46, 117, 110, 100, 101, 102, 95, 112, 97, 114, 97, 109, 40, 98, 44, 32, 112, 115, 41, 41, 32, 125, 32, 76, 101, 118, 101, 108, 86, 105, 101, 119, 58, 58, 90, 101, 114, 111, 32, 124, 32, 76, 101, 118, 101, 108, 86, 105, 101, 119, 58, 58, 77, 86, 97, 114, 40, 95, 41, 32, 61, 62, 32, 78, 111, 110, 101, 44, 32, 125, 32, 125]
  | .checkLevel => [102, 110, 32, 99, 104, 101, 99, 107, 95, 108, 101, 118, 101, 108, 40, 38, 109, 117, 116, 32, 115, 101, 108, 102, 44, 32, 108, 58, 32, 76, 101, 118, 101, 108, 73, 100, 41, 32, 45, 62, 32, 82, 60, 40, 41, 62, 32, 123, 32, 105, 102, 32, 33, 115, 101, 108, 102, 46, 115, 116, 46, 108, 101, 118, 101, 108, 40, 108, 41, 46, 104, 97, 115, 95, 112, 97, 114, 97, 109, 40, 41, 32, 124, 124, 32, 115, 101, 108, 102, 46, 113, 117, 101, 114, 121, 32, 123, 32, 114, 101, 116, 117, 114, 110, 32, 79, 107, 40, 40, 41, 41, 59, 32, 125, 32, 115, 101, 108, 102, 46, 115, 99, 111, 112, 101, 100, 32, 43, 61, 32, 49, 59, 32, 108, 101, 116, 32, 107, 101, 121, 32, 61, 32, 40, 115, 101, 108, 102, 46, 117, 112, 97, 114, 97, 109, 115, 46, 48, 44, 32, 108, 46, 48, 41, 59, 32, 108, 101, 116, 32, 115, 108, 111, 116, 32, 61, 32, 40, 109, 105, 120, 50, 40, 117, 54, 52, 58, 58, 102, 114, 111, 109, 40, 107, 101, 121, 46, 48, 41, 44, 32, 117, 54, 52, 58, 58, 102, 114, 111, 109, 40, 107, 101, 121, 46, 49, 41, 41, 32, 97, 115, 32, 117, 115, 105, 122, 101, 41, 32, 38, 32, 40, 76, 69, 86, 69, 76, 95, 79, 75, 32, 45, 32, 49, 41, 59, 32, 105, 102, 32, 115, 101, 108, 102, 46, 108, 101, 118, 101, 108, 95, 111, 107, 91, 115, 108, 111, 116, 93, 32, 61, 61, 32, 107, 101, 121, 32, 123, 32, 114, 101, 116, 117, 114, 110, 32, 79, 107, 40, 40, 41, 41, 59, 32, 125, 32, 105, 102, 32, 108, 101, 116, 32, 83, 111, 109, 101, 40, 112, 41, 32, 61, 32, 99, 114, 97, 116, 101, 58, 58, 108, 101, 118, 101, 108, 58, 58, 76, 101, 118, 101, 108, 79, 112, 115, 58, 58, 117, 110, 100, 101, 102, 95, 112, 97, 114, 97, 109, 40, 38, 115, 101, 108, 102, 46, 115, 116, 44, 32, 108, 44, 32, 38, 115, 101, 108, 102, 46, 117, 112, 97, 114, 97, 109, 95, 110, 97, 109, 101, 115, 41, 32, 123, 32, 114, 101, 116, 117, 114, 110, 32, 114, 101, 106, 101, 99, 116, 40, 102, 111, 114, 109, 97, 116, 33, 40, 34, 105, 110, 118, 97, 108, 105, 100, 32, 114, 101, 102, 101, 114, 101, 110, 99, 101, 32, 116, 111, 32, 117, 110, 100, 101, 102, 105, 110, 101, 100, 32, 117, 110, 105, 118, 101, 114, 115, 101, 32, 108, 101, 118, 101, 108, 32, 112, 97, 114, 97, 109, 101, 116, 101, 114, 32, 39, 123, 125, 39, 34, 44, 32, 115, 101, 108, 102, 46, 110, 97, 109, 101, 95, 115, 116, 114, 40, 112, 41, 32, 41, 41, 59, 32, 125, 32, 115, 101, 108, 102, 46, 108, 101, 118, 101, 108, 95, 111, 107, 91, 115, 108, 111, 116, 93, 32, 61, 32, 107, 101, 121, 59, 32, 79, 107, 40, 40, 41, 41, 32, 125]
  | .beginDecl => [112, 117, 98, 40, 115, 117, 112, 101, 114, 41, 32, 102, 110, 32, 98, 101, 103, 105, 110, 40, 38, 109, 117, 116, 32, 115, 101, 108, 102, 44, 32, 112, 115, 58, 32, 38, 91, 78, 97, 109, 101, 73, 100, 93, 41, 32, 123, 32, 108, 101, 116, 32, 108, 101, 118, 101, 108, 115, 58, 32, 115, 109, 97, 108, 108, 118, 101, 99, 58, 58, 83, 109, 97, 108, 108, 86, 101, 99, 60, 91, 76, 101, 118, 101, 108, 73, 100, 59, 32, 52, 93, 62, 32, 61, 32, 112, 115, 46, 105, 116, 101, 114, 40, 41, 46, 109, 97, 112, 40, 124, 38, 112, 124, 32, 115, 101, 108, 102, 46, 115, 116, 46, 109, 107, 95, 112, 97, 114, 97, 109, 40, 112, 41, 41, 46, 99, 111, 108, 108, 101, 99, 116, 40, 41, 59, 32, 115, 101, 108, 102, 46, 117, 112, 97, 114, 97, 109, 115, 32, 61, 32, 115, 101, 108, 102, 46, 115, 116, 46, 105, 110, 116, 101, 114, 110, 95, 108, 101, 118, 101, 108, 115, 40, 38, 108, 101, 118, 101, 108, 115, 41, 59, 32, 115, 101, 108, 102, 46, 117, 112, 97, 114, 97, 109, 95, 110, 97, 109, 101, 115, 46, 99, 108, 101, 97, 114, 40, 41, 59, 32, 115, 101, 108, 102, 46, 117, 112, 97, 114, 97, 109, 95, 110, 97, 109, 101, 115, 46, 101, 120, 116, 101, 110, 100, 95, 102, 114, 111, 109, 95, 115, 108, 105, 99, 101, 40, 112, 115, 41, 59, 32, 115, 101, 108, 102, 46, 101, 97, 103, 101, 114, 32, 61, 32, 102, 97, 108, 115, 101, 59, 32, 125]
  | .mix => [112, 117, 98, 40, 99, 114, 97, 116, 101, 41, 32, 102, 110, 32, 109, 105, 120, 50, 40, 120, 58, 32, 117, 54, 52, 44, 32, 121, 58, 32, 117, 54, 52, 41, 32, 45, 62, 32, 117, 54, 52, 32, 123, 32, 108, 101, 116, 32, 109, 32, 61, 32, 40, 120, 32, 94, 32, 48, 120, 57, 101, 51, 55, 95, 55, 57, 98, 57, 95, 55, 102, 52, 97, 95, 55, 99, 49, 53, 41, 46, 119, 114, 97, 112, 112, 105, 110, 103, 95, 109, 117, 108, 40, 48, 120, 98, 102, 53, 56, 95, 52, 55, 54, 100, 95, 49, 99, 101, 52, 95, 101, 53, 98, 57, 41, 59, 32, 108, 101, 116, 32, 114, 32, 61, 32, 40, 109, 32, 94, 32, 121, 41, 46, 119, 114, 97, 112, 112, 105, 110, 103, 95, 109, 117, 108, 40, 48, 120, 57, 52, 100, 48, 95, 52, 57, 98, 98, 95, 49, 51, 51, 49, 95, 49, 49, 101, 98, 41, 59, 32, 114, 32, 94, 32, 40, 114, 32, 62, 62, 32, 50, 57, 41, 32, 125]

def parse (p : ScopeProgram) (src : List Nat) : Option ScopeProgram := do
  let ts ← lex src
  let expected ← lex (grammar p)
  if ts=expected then some p else none

theorem source_undef : parse .undefParam ExactScope.undefRust=some .undefParam := by rfl
theorem source_check : parse .checkLevel ExactScope.checkRust=some .checkLevel := by rfl
theorem source_begin : parse .beginDecl ExactScope.beginRust=some .beginDecl := by rfl
theorem source_mix : parse .mix ExactScope.mixRust=some .mix := by rfl

/-- Full mathematical recursive semantics of the checked native undef_param,
with the flag lookup justified separately by published LevelRow.Valid. -/
def sourceUndef (ps : List Nat) (l : Level) : Option Nat :=
  if !(hasLevel l false) then none
  else match l with
  | .param p => if ps.contains p then none else some p
  | .succ a => sourceUndef ps a
  | .max a b | .imax a b => (sourceUndef ps a).orElse fun _ => sourceUndef ps b
  | .zero | .mvar _ => none

theorem param_flag_eq (l : Level) : hasLevel l false=hasParam l := by
  induction l <;> simp [hasLevel,hasParam, *]

theorem source_undef_eq (ps : List Nat) (l : Level) : sourceUndef ps l=undefParam ps l := by
  induction l <;> simp [sourceUndef,undefParam,param_flag_eq, *]

def executeUndef (src : List Nat) (ps : List Nat) (l : Level) : Option (Option Nat) := do
  let .undefParam ← parse .undefParam src | none
  some (sourceUndef ps l)

theorem actual_undef_scope (ps : List Nat) (l : Level) :
    executeUndef ExactScope.undefRust ps l=some none ↔ ∀ n∈params l,n∈ps := by
  simp [executeUndef,source_undef,source_undef_eq,undefParam_none]

def paramNames : List Level → Option (List Nat)
  | [] => some []
  | .param n::rest => do pure (n::(← paramNames rest))
  | _ => none

theorem names_readback (ps : List Nat) : paramNames (ps.map Level.param)=some ps := by
  induction ps <;> simp [paramNames, *]

theorem names_exact (ls : List Level) (ps : List Nat) (h : paramNames ls=some ps) :
    ls=ps.map Level.param := by
  induction ls generalizing ps with
  | nil => simp [paramNames] at h; subst ps; rfl
  | cons hd tl ih =>
    cases hd <;> simp [paramNames,Option.bind_eq_some_iff] at h
    obtain ⟨rest,hr,he⟩ := h
    subst ps
    simp [ih rest hr]

/-- Declaration begin maps each exact name into Level.param then interns the ordered
list. The logical list lookup is validated, so arbitrary name aliases cannot be supplied
for an independently chosen list ID. -/
def beginDecl (lists : SparseTable LevelListRow) (id : Nat) (ps : List Nat) : Option Nat := do
  let .beginDecl ← parse .beginDecl ExactScope.beginRust | none
  let row ← TableLookup lists id
  if row.trees=ps.map Level.param then some id else none

theorem begin_exact (lists : SparseTable LevelListRow) (id : Nat) (ps : List Nat)
    (h : beginDecl lists id ps=some id) :
    ∃ row,TableLookup lists id=some row ∧ paramNames row.trees=some ps := by
  simp [beginDecl,source_begin,Option.bind_eq_some_iff] at h
  obtain ⟨row,hr,he⟩ := h
  exact ⟨row,hr,by rw [he]; exact names_readback ps⟩

#print axioms source_undef
#print axioms source_check
#print axioms source_begin
#print axioms source_mix
#print axioms param_flag_eq
#print axioms source_undef_eq
#print axioms actual_undef_scope
#print axioms names_readback
#print axioms names_exact
#print axioms begin_exact
end RustScope
