import Sparse
import ClosedRust
namespace SleanMetadata
open RustWord RustClosed
set_option maxHeartbeats 8000000

/-- Native shape-specific metadata projection from M44, but every local pack
invokes the checked parser/interpreter of the exact actual ExprNode::make
body. Shape branch selection itself is still reviewed mapping. -/
def Raw.assembleParsed : Raw Row→Option Row
  | .bvar i => do
    pure ⟨.bvar i, ← executeMake ExactWords.makeRust false false 0 (min (i+1) wordMax)
      (if i<31 then 1 <<< i else wordMax)⟩
  | .fvar own => do pure ⟨.fvar own, ← executeMake ExactWords.makeRust false false (1 ||| if own then 32 else 0) 0 0⟩
  | .mvar => do pure ⟨.mvar, ← executeMake ExactWords.makeRust false false 2 0 0⟩
  | .sort f => do pure ⟨.sort f, ← executeMake ExactWords.makeRust false false (levelExprFlags f) 0 0⟩
  | .const f => do pure ⟨.const f, ← executeMake ExactWords.makeRust false false (levelExprFlags f) 0 0⟩
  | .app a b => do pure ⟨.app a.tree b.tree, ← executeMake ExactWords.makeRust false false
    (nativeFlags a.packed ||| nativeFlags b.packed) (nativeWider a.packed b.packed)
    (nativeSupportForParent a.packed ||| nativeSupportForParent b.packed)⟩
  | .lam a b => do pure ⟨.lam a.tree b.tree, ← executeMake ExactWords.makeRust false false
    (nativeFlags a.packed ||| nativeFlags b.packed) (max (nativeRange a.packed) (nativeUnder (nativeRange b.packed)))
    (nativeSupportForParent a.packed ||| nativeSupportUnder (nativeSupportForParent b.packed))⟩
  | .pi a b => do pure ⟨.pi a.tree b.tree, ← executeMake ExactWords.makeRust false false
    (nativeFlags a.packed ||| nativeFlags b.packed) (max (nativeRange a.packed) (nativeUnder (nativeRange b.packed)))
    (nativeSupportForParent a.packed ||| nativeSupportUnder (nativeSupportForParent b.packed))⟩
  | .letE a b c => do pure ⟨.letE a.tree b.tree c.tree, ← executeMake ExactWords.makeRust true false
    (nativeFlags a.packed ||| nativeFlags b.packed ||| nativeFlags c.packed)
    (max (nativeWider a.packed b.packed) (nativeUnder (nativeRange c.packed))) 0⟩
  | .natLit => do pure ⟨.natLit, ← executeMake ExactWords.makeRust false false 0 0 0⟩
  | .strLit => do pure ⟨.strLit, ← executeMake ExactWords.makeRust false false 0 0 0⟩
  | .mdata a => do pure ⟨.mdata a.tree, ← executeMake ExactWords.makeRust false false
    (nativeFlags a.packed) (nativeRange a.packed) (nativeSupportForParent a.packed)⟩
  | .proj a => do pure ⟨.proj a.tree, ← executeMake ExactWords.makeRust false false
    (nativeFlags a.packed) (nativeRange a.packed) (nativeSupportForParent a.packed)⟩

theorem parsed_assemble_exact (r : Raw Row) : r.assembleParsed=some r.assemble := by
  cases r <;> simp only [Raw.assembleParsed,actual_make_semantics,Raw.assemble] <;> rfl

def publishParsed (st : SparseTable Row) (id : Nat) (raw : Raw Nat) : Option (SparseTable Row) := do
  if raw.earlier id then
    let resolved ← raw.mapM (TableLookup st)
    let row ← resolved.assembleParsed
    fill st id row
  else none

theorem publish_parsed_exact (st : SparseTable Row) (id : Nat) (raw : Raw Nat) :
    publishParsed st id raw=publishSparse st id raw := by
  unfold publishParsed publishSparse
  split
  · cases h : raw.mapM (TableLookup st) with
    | none => simp
    | some r => simp [parsed_assemble_exact]
  · rfl

def parsedReplay (st : SparseTable Row) : List (Nat×Raw Nat)→Option (SparseTable Row)
  | [] => some st
  | (id,raw)::rest => do parsedReplay (← publishParsed st id raw) rest

theorem parsed_replay_exact (st : SparseTable Row) (steps : List (Nat×Raw Nat)) :
    parsedReplay st steps=sparseReplay st steps := by
  induction steps generalizing st with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨id,raw⟩
    simp only [parsedReplay,sparseReplay,publish_parsed_exact]
    cases h : publishSparse st id raw with
    | none => rfl
    | some next => exact ih next

/-- Actual parsed make body and actual parsed check_closed guard composed with
a checked publication sequence from all holes. No external arbitrary row
readback premise in theorem: the source-style sparse logical model invariant
is established by the checked transition/replay proofs. -/
theorem parsed_published_closed (n : Nat) (final : SparseTable Row) (steps : List (Nat×Raw Nat))
    (h : parsedReplay (List.replicate n none) steps=some final) (id : Nat) (row : Row)
    (hr : TableLookup final id=some row)
    (accepted : executeClosed ExactClosed.checkRust true (some row.packed)=some true) :
    ScopedAt row.tree 0 ∧ contains row.tree .fvar=false ∧
      contains row.tree .exprMVar=false ∧ contains row.tree .levelMVar=false := by
  rw [parsed_replay_exact] at h
  have hv := table_lookup_valid final _ (sparse_replay_established n final steps h) id row hr
  unfold Row.Valid at hv
  rw [hv] at accepted
  exact source_closed_accept_semantic row.tree accepted

#print axioms parsed_assemble_exact
#print axioms publish_parsed_exact
#print axioms parsed_replay_exact
#print axioms parsed_published_closed
end SleanMetadata
