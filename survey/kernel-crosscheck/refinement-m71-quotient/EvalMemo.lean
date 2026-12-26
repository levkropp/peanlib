import EvalSemantics
import Dirty
namespace RustEval
open Lean4Lean RustApp RustScope
set_option maxHeartbeats 8000000

def evalOpenSlot (k : EvalKey) : Nat :=
  (mix (k.expr.toUInt64 ||| (k.sub.toUInt64 <<< 32)) k.env.toUInt64).toNat &&& 16383
def evalClosedSlot (k : EvalKey) : Nat := k.expr &&& 32767

theorem open_slot_bound (k : EvalKey) : evalOpenSlot k<16384 :=
  Nat.and_lt_two_pow _ (n:=14) (by decide)
theorem closed_slot_bound (k : EvalKey) : evalClosedSlot k<32768 :=
  Nat.and_lt_two_pow _ (n:=15) (by decide)

structure EvalEntry where
  key : EvalKey
  value : VExpr
structure EvalCache where
  openTable : SlotCache EvalEntry
  closedTable : SlotCache EvalEntry
  openDirty : DirtyState
  closedDirty : DirtyState
  memo : EvalKey→Option VExpr
def EvalCache.empty : EvalCache :=
  ⟨emptySlots _,emptySlots _,DirtyState.empty,DirtyState.empty,fun _=>none⟩

def DirectValid (db : EvalDb) (t : SlotCache EvalEntry) : Prop :=
  ∀ i e,t i=some e→evalExpected db e.key=some e.value

def MemoValid (db : EvalDb) (c : EvalCache) : Prop :=
  DirtyValid 16384 c.openDirty c.openTable ∧ DirtyValid 32768 c.closedDirty c.closedTable ∧
  DirectValid db c.openTable ∧ DirectValid db c.closedTable ∧
  (∀ k v,c.memo k=some v→k.env=0 ∧ evalExpected db k=some v)

theorem eval_empty_valid (db : EvalDb) : MemoValid db EvalCache.empty := by
  refine ⟨dirty_empty_valid _ _,dirty_empty_valid _ _,?_,?_,?_⟩ <;> intro i e h <;> cases h

def evalDirectWrite (c : EvalCache) (k : EvalKey) (out : VExpr) : EvalCache :=
  if k.env=0 then {c with
    closedTable:=writeSlot c.closedTable (evalClosedSlot k) (some ⟨k,out⟩)
    closedDirty:=mark c.closedDirty (evalClosedSlot k) 32768}
  else {c with
    openTable:=writeSlot c.openTable (evalOpenSlot k) (some ⟨k,out⟩)
    openDirty:=mark c.openDirty (evalOpenSlot k) 16384}

theorem direct_write_valid (db : EvalDb) (t : SlotCache EvalEntry) (i : Nat) (k : EvalKey) (out : VExpr)
    (v : DirectValid db t) (h : evalExpected db k=some out) :
    DirectValid db (writeSlot t i (some ⟨k,out⟩)) := by
  intro j e he
  unfold writeSlot at he
  split at he
  · cases he;exact h
  · exact v _ _ he

theorem eval_direct_write_valid (db : EvalDb) (c : EvalCache) (k : EvalKey) (out : VExpr)
    (v : MemoValid db c) (h : evalExpected db k=some out) :
    MemoValid db (evalDirectWrite c k out) := by
  unfold evalDirectWrite
  split
  · exact ⟨v.1,dirty_write_valid _ _ _ _ _ v.2.1 (closed_slot_bound k),v.2.2.1,
      direct_write_valid _ _ _ _ _ v.2.2.2.1 h,v.2.2.2.2⟩
  · exact ⟨dirty_write_valid _ _ _ _ _ v.1 (open_slot_bound k),v.2.1,
      direct_write_valid _ _ _ _ _ v.2.2.1 h,v.2.2.2.1,v.2.2.2.2⟩

def persistentWrite (c : EvalCache) (k : EvalKey) (out : VExpr) : EvalCache :=
  if k.env=0 then {c with memo:=fun j=>if j=k then some out else c.memo j} else c

theorem persistent_write_valid (db : EvalDb) (c : EvalCache) (k : EvalKey) (out : VExpr)
    (v : MemoValid db c) (h : evalExpected db k=some out) : MemoValid db (persistentWrite c k out) := by
  unfold persistentWrite
  split
  · rename_i hclosed
    refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,?_⟩
    intro j t ht
    change (if j=k then some out else c.memo j)=some t at ht
    split at ht
    · rename_i he
      subst j
      cases ht
      exact ⟨hclosed,h⟩
    · exact v.2.2.2.2 _ _ ht
  · exact v

def evalDirectRead (c : EvalCache) (k : EvalKey) : Option VExpr :=
  (if k.env=0 then c.closedTable (evalClosedSlot k) else c.openTable (evalOpenSlot k)).bind fun e=>
    if e.key=k then some e.value else none

theorem direct_read_sound (db : EvalDb) (c : EvalCache) (k : EvalKey) (out : VExpr)
    (v : MemoValid db c) (h : evalDirectRead c k=some out) :
    evalExpected db k=some out := by
  unfold evalDirectRead at h
  change ((if k.env=0 then c.closedTable (evalClosedSlot k) else c.openTable (evalOpenSlot k)).bind
     fun e=>if e.key=k then some e.value else none)=some out at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨e,he,hh⟩ := h
  by_cases hk : e.key=k
  · simp [hk] at hh
    subst out
    rw [←hk]
    split at he
    · exact v.2.2.2.1 _ _ he
    · exact v.2.2.1 _ _ he
  · simp [hk] at hh

/-- A direct cache miss consults the full persistent memo only in the empty
environment branch. Otherwise independent supported evaluator readback is
required. Native runtime evaluator/ID correspondence is a distinct gap. -/
def evalSlow (db : EvalDb) (c : EvalCache) (k : EvalKey) : Option (VExpr × EvalCache) :=
  match (if k.env=0 then c.memo k else none) with
  | some out => some (out,evalDirectWrite c k out)
  | none => (evalExpected db k).map fun out=>
      (out,evalDirectWrite (persistentWrite c k out) k out)

theorem eval_slow_sound (db : EvalDb) (c next : EvalCache) (k : EvalKey) (out : VExpr)
    (v : MemoValid db c) (h : evalSlow db c k=some (out,next)) :
    evalExpected db k=some out ∧ MemoValid db next := by
  unfold evalSlow at h
  split at h
  · rename_i r hr
    cases h
    have hm : c.memo k=some out := by split at hr <;> simp_all
    have hh := (v.2.2.2.2 _ _ hm).2
    exact ⟨hh,eval_direct_write_valid _ _ _ _ v hh⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨r,hr,hpair⟩ := h
    cases hpair
    exact ⟨hr,eval_direct_write_valid _ _ _ _ (persistent_write_valid _ _ _ _ v hr) hr⟩

def evalStep (db : EvalDb) (c : EvalCache) (k : EvalKey) : Option (VExpr × EvalCache) :=
  if parseApp ExactEvalMemo.nodeRust EvalMemoGrammar.nodeRust &&
    parseApp ExactEvalMemo.slowRust EvalMemoGrammar.slowRust then do
    let (q,bypass) ← selectKey db k
    if bypass then (evalExpected db q).map fun out=>(out,c)
    else match evalDirectRead c q with
      | some out => some (out,c)
      | none => evalSlow db c q
  else none

theorem eval_step_sound (db : EvalDb) (c next : EvalCache) (k : EvalKey) (out : VExpr)
    (v : MemoValid db c) (h : evalStep db c k=some (out,next)) :
    evalExpected db k=some out ∧ MemoValid db next := by
  unfold evalStep at h
  rw [source_eval_node,source_eval_slow] at h
  change ((selectKey db k).bind fun (q,bypass)=>
    if bypass then (evalExpected db q).map fun out=>(out,c)
    else match evalDirectRead c q with
      | some out => some (out,c)
      | none => evalSlow db c q)=some (out,next) at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨q,bypass⟩,hq,hh⟩ := h
  rw [←select_key_semantic _ _ _ _ hq]
  cases bypass with
  | true =>
    change (evalExpected db q).map (fun r=>(r,c))=some (out,next) at hh
    rw [Option.map_eq_some_iff] at hh
    obtain ⟨r,hr,hpair⟩ := hh
    cases hpair
    exact ⟨hr,v⟩
  | false =>
    change (match evalDirectRead c q with
      | some r=>some (r,c)
      | none=>evalSlow db c q)=some (out,next) at hh
    cases hr : evalDirectRead c q with
    | some r =>
      rw [hr] at hh
      cases hh
      exact ⟨direct_read_sound _ _ _ _ v hr,v⟩
    | none =>
      rw [hr] at hh
      exact eval_slow_sound _ _ _ _ _ v hh

def evalClear (c : EvalCache) : EvalCache :=
  ⟨clearDirty c.openDirty c.openTable,clearDirty c.closedDirty c.closedTable,
   DirtyState.empty,DirtyState.empty,fun _=>none⟩

theorem eval_clear_exact (db : EvalDb) (c : EvalCache) (v : MemoValid db c) :
    evalClear c=EvalCache.empty := by
  unfold evalClear EvalCache.empty
  rw [dirty_clear_empty _ _ _ v.1,dirty_clear_empty _ _ _ v.2.1]

theorem eval_clear_reuse (db other : EvalDb) (c : EvalCache) (v : MemoValid db c) :
    MemoValid other (evalClear c) := by
  rw [eval_clear_exact _ _ v]
  exact eval_empty_valid _
#print axioms open_slot_bound
#print axioms closed_slot_bound
#print axioms eval_empty_valid
#print axioms direct_write_valid
#print axioms eval_direct_write_valid
#print axioms persistent_write_valid
#print axioms direct_read_sound
#print axioms eval_slow_sound
#print axioms eval_step_sound
#print axioms eval_clear_exact
#print axioms eval_clear_reuse
end RustEval
