import Reach
import MemoReach
namespace RustMemo
open Lean4Lean RustEval RustScope
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Exact tuple Hash32 (expr, env, sub), distinct from direct open index
(expr, sub, env). Native tuple's final OR 1 reserves zero for empty slots. -/
def evalHash (k : EvalKey) : UInt32 :=
  ((mix (k.expr.toUInt64 ||| (k.env.toUInt64 <<< 32)) k.sub.toUInt64 >>> 32).toUInt32) ||| 1

def EvalJudg (db : EvalDb) (k : EvalKey) (v : VExpr) : Prop :=
  k.env=0 ∧ evalExpected db k=some v
abbrev EvalMap := MapState EvalKey VExpr

theorem physical_eval_memo_hit (db : EvalDb) (m : EvalMap) (k : EvalKey) (out : VExpr)
    (r : MapReach evalHash (EvalJudg db) m)
    (hit : sourceGet m.bits m.table evalHash k=some out) :
    k.env=0 ∧ evalExpected db k=some out :=
  reachable_get_sound evalHash (EvalJudg db) m k out r hit

theorem physical_eval_memo_insert (db : EvalDb) (m next : EvalMap) (most : Nat) (k : EvalKey)
    (out : VExpr) (r : MapReach evalHash (EvalJudg db) m) (closed : k.env=0)
    (he : evalExpected db k=some out)
    (h : sourceInsert evalHash most m k out=some next) :
    MapReach evalHash (EvalJudg db) next :=
  .insert r ⟨closed,he⟩ h

theorem physical_eval_memo_reset (db other : EvalDb) (m next : EvalMap) (keep : Nat)
    (r : MapReach evalHash (EvalJudg db) m) (h : sourceReset m keep=some next) :
    MapReach evalHash (EvalJudg other) next :=
  .reset r h

structure PhysicalEval where
  direct : EvalCache
  persistent : EvalMap

def PhysicalValid (db : EvalDb) (p : PhysicalEval) : Prop :=
  MemoValid db p.direct ∧ MapReach evalHash (EvalJudg db) p.persistent

def physEmpty (bits : Nat) : PhysicalEval :=
  ⟨EvalCache.empty,MapState.empty _ _ bits⟩
theorem phys_empty_valid (db : EvalDb) (bits : Nat) : PhysicalValid db (physEmpty bits) :=
  ⟨eval_empty_valid _,.empty _ _ _⟩

/-- Physical model: the persistent map no longer uses arbitrary functional
lookup, but the independently proved exact key source probing algorithm.
Direct cache's obsolete logical memo field stays unused. -/
def physStore (db : EvalDb) (p : PhysicalEval) (most : Nat) (k : EvalKey) (out : VExpr) :
    Option PhysicalEval := do
  let m ← if k.env=0 then sourceInsert evalHash most p.persistent k out else some p.persistent
  pure ⟨evalDirectWrite p.direct k out,m⟩

theorem phys_store_valid (db : EvalDb) (p next : PhysicalEval) (most : Nat) (k : EvalKey) (out : VExpr)
    (v : PhysicalValid db p) (he : evalExpected db k=some out)
    (h : physStore db p most k out=some next) : PhysicalValid db next := by
  unfold physStore at h
  split at h
  · rename_i hc
    change ((sourceInsert evalHash most p.persistent k out).bind
      fun m=>some ⟨evalDirectWrite p.direct k out,m⟩)=some next at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨m,hm,hn⟩ := h
    cases hn
    exact ⟨eval_direct_write_valid _ _ _ _ v.1 he,physical_eval_memo_insert _ _ _ _ _ _ v.2 hc he hm⟩
  · change some ⟨evalDirectWrite p.direct k out,p.persistent⟩=some next at h
    cases h
    exact ⟨eval_direct_write_valid _ _ _ _ v.1 he,v.2⟩

def physSlow (db : EvalDb) (p : PhysicalEval) (most : Nat) (k : EvalKey) :
    Option (VExpr × PhysicalEval) :=
  match if k.env=0 then sourceGet p.persistent.bits p.persistent.table evalHash k else none with
  | some out=>some (out,{p with direct:=evalDirectWrite p.direct k out})
  | none=> (evalExpected db k).bind fun out=>(physStore db p most k out).map fun next=>(out,next)

theorem phys_slow_sound (db : EvalDb) (p next : PhysicalEval) (most : Nat) (k : EvalKey) (out : VExpr)
    (v : PhysicalValid db p) (h : physSlow db p most k=some (out,next)) :
    evalExpected db k=some out ∧ PhysicalValid db next := by
  unfold physSlow at h
  split at h
  · rename_i r hr
    cases h
    have hit : sourceGet p.persistent.bits p.persistent.table evalHash k=some out := by
      split at hr <;> simp_all
    have he := (physical_eval_memo_hit _ _ _ _ v.2 hit).2
    exact ⟨he,eval_direct_write_valid _ _ _ _ v.1 he,v.2⟩
  · rw [Option.bind_eq_some_iff] at h
    obtain ⟨r,hr,hh⟩ := h
    rw [Option.map_eq_some_iff] at hh
    obtain ⟨m,hm,hpair⟩ := hh
    cases hpair
    exact ⟨hr,phys_store_valid _ _ _ _ _ _ v hr hm⟩

#print axioms physical_eval_memo_hit
#print axioms physical_eval_memo_insert
#print axioms physical_eval_memo_reset
#print axioms phys_empty_valid
#print axioms phys_store_valid
#print axioms phys_slow_sound
end RustMemo
