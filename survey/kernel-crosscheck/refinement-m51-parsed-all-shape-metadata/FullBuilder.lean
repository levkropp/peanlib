import OtherSem
namespace RustOther
open SleanMetadata RustBuild RustWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

/-- BITS_EXTRA is big literal/let nonDep payload, intentionally erased by the
metadata projection. Other relevant cached bits/support/range are preserved. -/
def stripExtra (p : Packed) : Packed := ⟨nativeFlags p,p.lbr,p.sup⟩

theorem make_extra_projection (isLet extra : Bool) (flags r s : Nat) :
    stripExtra (nativeMake isLet extra flags r s)=nativeMake isLet false (flags &&& 47) r s := by
  cases extra <;> simp [stripExtra,nativeMake,nativeFlags,Nat.and_or_distrib_right]

theorem flags_mask_idem (p : Packed) : nativeFlags p &&& 47=nativeFlags p := by
  simp [nativeFlags,Nat.and_assoc]

theorem flags_three_mask (a b c : Packed) :
    (nativeFlags a ||| nativeFlags b ||| nativeFlags c) &&& 47 =
      nativeFlags a ||| nativeFlags b ||| nativeFlags c := by
  simp only [Nat.and_or_distrib_right,flags_mask_idem]

theorem representative_owner (own : Bool) :
    (decide ((if own then 0 else halfWord) &&& halfWord=0))=own := by
  cases own <;> decide

/-- All expression metadata shape branches now use actual parsed source
fragments and parsed helpers/make. The Boolean selects the private extra
flag for Let or chooses small/big Nat representation; neither changes
metadata projection. The FVar model's own bit is represented by one raw
ID for each ownership class; fvar_source_semantics itself is universal in raw ID. -/
def fullAssemble (mode : Bool) : Raw Row→Option Row
  | .bvar i => do pure ⟨.bvar i, ← executeBranch bvarTemplate ExactOther.bvarRust false
      (input i 0 0 false zeroPacked zeroPacked zeroPacked) [.lbr,.sup]⟩
  | .fvar own => do pure ⟨.fvar own, ← executeBranch fvarTemplate ExactOther.fvarRust false
      (input 0 (if own then 0 else halfWord) 0 false zeroPacked zeroPacked zeroPacked) [.own,.flags]⟩
  | .mvar => do pure ⟨.mvar, ← executeBranch mvarTemplate ExactOther.mvarRust false emptyInput []⟩
  | .sort f => do pure ⟨.sort f, ← executeBranch sortTemplate ExactOther.sortRust false
      (input 0 0 f false zeroPacked zeroPacked zeroPacked) [.flags]⟩
  | .const f => do pure ⟨.const f, ← executeBranch constTemplate ExactOther.constRust false
      (input 0 0 f false zeroPacked zeroPacked zeroPacked) [.flags]⟩
  | .app a b => do
      let [] ← parseFragment appTemplate ExactOther.appRust | none
      pure ⟨.app a.tree b.tree, ← executeBuilder false ExactBuild.appRust a.packed b.packed⟩
  | .lam a b => do
      let [] ← parseFragment lamTemplate ExactOther.lamRust | none
      pure ⟨.lam a.tree b.tree, ← executeBuilder true ExactBuild.binderRust a.packed b.packed⟩
  | .pi a b => do
      let [] ← parseFragment piTemplate ExactOther.piRust | none
      pure ⟨.pi a.tree b.tree, ← executeBuilder true ExactBuild.binderRust a.packed b.packed⟩
  | .letE a b c => do
      let p ← executeBranch letTemplate ExactOther.letRust true (input 0 0 0 mode a.packed b.packed c.packed) [.flags,.lbr]
      pure ⟨.letE a.tree b.tree c.tree,stripExtra p⟩
  | .natLit => do
      if mode then
        let p ← executeBranch natBigTemplate ExactOther.natBigRust false emptyInput []
        pure ⟨.natLit,stripExtra p⟩
      else pure ⟨.natLit, ← executeBranch natSmallTemplate ExactOther.natSmallRust false emptyInput []⟩
  | .strLit => do pure ⟨.strLit, ← executeBranch strTemplate ExactOther.strRust false emptyInput []⟩
  | .mdata a => do pure ⟨.mdata a.tree, ← executeBranch mdataTemplate ExactOther.mdataRust false
      (input 0 0 0 false a.packed zeroPacked zeroPacked) []⟩
  | .proj a => do pure ⟨.proj a.tree, ← executeBranch projTemplate ExactOther.projRust false
      (input 0 0 0 false a.packed zeroPacked zeroPacked) []⟩

theorem all_source_assemble_exact (mode : Bool) (r : Raw Row) :
    fullAssemble mode r=some r.assemble := by
  cases r <;> simp only [fullAssemble,bvar_source_semantics,fvar_source_semantics,mvar_source_semantics,
    sort_source_semantics,const_source_semantics,app_parse,lam_parse,pi_parse,actual_app_semantics,actual_binder_semantics,
    let_source_semantics,nat_small_source_semantics,nat_big_source_semantics,str_source_semantics,mdata_source_semantics,
    proj_source_semantics,Raw.assemble] <;> try rfl
  case fvar owned => cases owned <;> rfl
  case letE a b c =>
    change some (Row.mk (.letE a.tree b.tree c.tree) (stripExtra (nativeMake true mode
      (nativeFlags a.packed ||| nativeFlags b.packed ||| nativeFlags c.packed)
      (max (nativeWider a.packed b.packed) (nativeUnder (nativeRange c.packed))) supportNone))) = _
    rw [make_extra_projection,flags_three_mask]
    rfl
  case natLit =>
    cases mode <;> rfl

def fullPublish (st : SparseTable Row) (id : Nat) (mode : Bool) (raw : Raw Nat) : Option (SparseTable Row) := do
  if raw.earlier id then
    let resolved ← raw.mapM (TableLookup st)
    let row ← fullAssemble mode resolved
    fill st id row
  else none

theorem full_publish_exact (st : SparseTable Row) (id : Nat) (mode : Bool) (raw : Raw Nat) :
    fullPublish st id mode raw=publishSparse st id raw := by
  unfold fullPublish publishSparse
  split
  · cases raw.mapM (TableLookup st)
    · rfl
    · simp [all_source_assemble_exact]
  · rfl

abbrev Step := Nat×Bool×Raw Nat

def eraseModes (steps : List Step) : List (Nat×Raw Nat) :=
  steps.map (fun s => (s.1,s.2.2))

def fullReplay (st : SparseTable Row) : List Step→Option (SparseTable Row)
  | [] => some st
  | (id,mode,raw)::rest => do fullReplay (← fullPublish st id mode raw) rest

theorem full_replay_exact (st : SparseTable Row) (steps : List Step) :
    fullReplay st steps=sparseReplay st (eraseModes steps) := by
  induction steps generalizing st with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i,m,r⟩
    simp only [fullReplay,eraseModes,List.map_cons,sparseReplay,full_publish_exact]
    cases publishSparse st i r
    · rfl
    · exact ih _

/-- All actual build_other branch metadata formulas and hot builder calls,
make and closed guard interpreted from actual tagged source bytes, via a
checked sparse logical publication sequence whose row invariant is established
from all holes. Native concrete memory/executable correspondence remains open. -/
theorem all_source_published_closed (n : Nat) (final : SparseTable Row) (steps : List Step)
    (h : fullReplay (List.replicate n none) steps=some final) (id : Nat) (row : Row)
    (hr : TableLookup final id=some row)
    (accepted : RustClosed.executeClosed ExactClosed.checkRust true (some row.packed)=some true) :
    ScopedAt row.tree 0 ∧ contains row.tree .fvar=false ∧
      contains row.tree .exprMVar=false ∧ contains row.tree .levelMVar=false := by
  rw [full_replay_exact] at h
  have hv := table_lookup_valid final _ (sparse_replay_established n final (eraseModes steps) h) id row hr
  unfold Row.Valid at hv
  rw [hv] at accepted
  exact RustClosed.source_closed_accept_semantic row.tree accepted

#print axioms make_extra_projection
#print axioms all_source_assemble_exact
#print axioms full_publish_exact
#print axioms full_replay_exact
#print axioms all_source_published_closed
end RustOther
