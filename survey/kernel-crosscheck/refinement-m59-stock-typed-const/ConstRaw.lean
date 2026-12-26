import InstExpr
import NameUnique
namespace RustInst
open KernelLevels RustConst RustCheck RustTypedReadback RustByteGate RustScope RustLevelFlags SleanMetadata Lean4Lean
set_option maxHeartbeats 8000000

/-- Actual-source-model const_type miss: get the unique authenticated
original constant declaration, exact raw declared type, check mk_sub arity,
then raw semantic level substitution (empty term environment). Result retains
named levels; the memo must not cache positional translation dependent on
a later declaration's universe-list numbering. -/
def computeConstRaw (rows : List WRow) (db : Db) (c ls : Nat) : Option RawExpr := do
  let t ← originalTheoremAt rows c
  let sig ← readTarget rows t
  let vals ← TableLookup db.lists ls
  let sub ← makeSub t.levelParams vals.trees
  some (substTerms sub sig.rawType)

abbrev ConstMemo := Key→Option RawExpr
def emptyConstMemo : ConstMemo := fun _=>none
def ConstMemoValid (rows : List WRow) (db : Db) (m : ConstMemo) : Prop :=
  ∀ k out,m k=some out→computeConstRaw rows db k.1 k.2=some out

theorem empty_const_memo (rows : List WRow) (db : Db) : ConstMemoValid rows db emptyConstMemo := by
  intro k out h;cases h

def writeConstMemo (m : ConstMemo) (k : Key) (out : RawExpr) : ConstMemo :=
  fun j=>if j=k then some out else m j

theorem write_const_memo (rows : List WRow) (db : Db) (m : ConstMemo) (k : Key) (out : RawExpr)
    (v : ConstMemoValid rows db m) (h : computeConstRaw rows db k.1 k.2=some out) :
    ConstMemoValid rows db (writeConstMemo m k out) := by
  intro j r hr
  unfold writeConstMemo at hr
  split at hr
  · rename_i he
    cases hr;subst j;exact h
  · exact v _ _ hr

def constTypeRaw (rows : List WRow) (db : Db) (m : ConstMemo) (c ls : Nat) :
    Option (ConstMemo×RawExpr) :=
  match m (c,ls) with
  | some out => some (m,out)
  | none => do
    let out ← computeConstRaw rows db c ls
    some (writeConstMemo m (c,ls) out,out)

theorem const_type_cache_sound (rows : List WRow) (db : Db) (m next : ConstMemo) (c ls : Nat) (out : RawExpr)
    (v : ConstMemoValid rows db m) (h : constTypeRaw rows db m c ls=some (next,out)) :
    ConstMemoValid rows db next ∧ computeConstRaw rows db c ls=some out := by
  unfold constTypeRaw at h
  split at h
  · rename_i x hx
    cases h;exact ⟨v,v _ _ hx⟩
  · change ((computeConstRaw rows db c ls).bind fun x=>some (writeConstMemo m (c,ls) x,x))=some (next,out) at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,he⟩ := h
    cases he
    exact ⟨write_const_memo _ _ _ _ _ v hx,hx⟩

inductive ConstReach (rows : List WRow) (db : Db) : ConstMemo→Prop where
  | start : ConstReach rows db emptyConstMemo
  | next {m next : ConstMemo} {c ls : Nat} {out : RawExpr}
      (old : ConstReach rows db m) (h : constTypeRaw rows db m c ls=some (next,out)) : ConstReach rows db next
  | clear {m : ConstMemo} (old : ConstReach rows db m) : ConstReach rows db emptyConstMemo

theorem const_reach_valid (rows : List WRow) (db : Db) {m : ConstMemo} (r : ConstReach rows db m) :
    ConstMemoValid rows db m := by
  induction r
  case start => exact empty_const_memo _ _
  case next old h ih => exact (const_type_cache_sound _ _ _ _ _ _ _ ih h).1
  case clear => exact empty_const_memo _ _

theorem compute_const_raw_exact (rows : List WRow) (db : Db) (c ls : Nat) (out : RawExpr)
    (h : computeConstRaw rows db c ls=some out) :
    ∃ t sig vals sub,originalTheoremAt rows c=some t ∧ readTarget rows t=some sig ∧
      TableLookup db.lists ls=some vals ∧ sub.ps=t.levelParams ∧ sub.values=vals.trees ∧
      sub.Valid ∧ out=substTerms sub sig.rawType := by
  change ((originalTheoremAt rows c).bind fun t=>(readTarget rows t).bind fun sig=>
    (TableLookup db.lists ls).bind fun vals=>(makeSub t.levelParams vals.trees).bind fun sub=>
    some (substTerms sub sig.rawType))=some out at h
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨t,ht,sig,hs,vals,hv,sub,hsub,he⟩ := h
  have hmk := make_sub_exact _ _ _ hsub
  exact ⟨t,sig,vals,sub,ht,hs,hv,hmk.1,hmk.2.1,hmk.2.2,he.symm⟩

#print axioms empty_const_memo
#print axioms write_const_memo
#print axioms const_type_cache_sound
#print axioms const_reach_valid
#print axioms compute_const_raw_exact
end RustInst
