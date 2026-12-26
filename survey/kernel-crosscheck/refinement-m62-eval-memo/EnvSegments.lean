import EvalSource
import Unread
import ClosureSubst
namespace RustEval
open Lean4Lean RustApp
set_option maxHeartbeats 8000000

/-- Logical run/frame front: source env_get first indexes the own front
and otherwise subtracts its length and follows the tail. The skip variant
uses an exact concatenated front of longer length. -/
def lookupSegment (front tail : PartialEnv) (i : Nat) : Option VExpr :=
  if i<front.length then lookup front i else lookup tail (i-front.length)

theorem lookup_segment_exact (front tail : PartialEnv) (i : Nat) :
    lookupSegment front tail i=lookup (front++tail) i := by
  unfold lookupSegment lookup
  split
  · rw [List.getElem?_append_left (by assumption)]
  · rw [List.getElem?_append_right (by omega)]

theorem lookup_skip_exact (front middle tail : PartialEnv) (i : Nat)
    (h : front.length+middle.length≤i) :
    lookup (front++middle++tail) i=lookup tail (i-(front.length+middle.length)) := by
  unfold lookup
  rw [List.getElem?_append_right (by simpa using h)]
  simp

/-- Reverse the caller's chronological stack pushes, as mk_frame does. -/
def pushValues (vals : List (Option VExpr)) (env : PartialEnv) : PartialEnv :=
  vals.foldl (fun e v=>v::e) env

theorem push_values_exact (vals : List (Option VExpr)) (env : PartialEnv) :
    pushValues vals env=vals.reverse++env := by
  induction vals generalizing env with
  | nil => rfl
  | cons v vs ih =>
    change pushValues vs (v::env)=(v::vs).reverse++env
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem frame_merge_exact (vals run frame tail : PartialEnv) :
    pushValues vals (run++frame++tail)=(vals.reverse++run++frame)++tail := by
  rw [push_values_exact]
  simp [List.append_assoc]

theorem frame_partition_exact (valsA valsB env : PartialEnv) :
    pushValues valsB (pushValues valsA env)=pushValues (valsA++valsB) env := by
  simp [push_values_exact,List.reverse_append,List.append_assoc]

/-- Abstract growing arena of exact semantic environments; repeated IDs
can only be reused on full content equality (hash is no evidence).
The independently checked result binds its exact list contents. -/
abbrev EnvArena := List PartialEnv
def internEnv (arena : EnvArena) (candidate : PartialEnv) (claimed : Option Nat) :
    Option (EnvArena × Nat) :=
  match claimed with
  | some i => if arena[i]?=some candidate then some (arena,i) else none
  | none => some (arena++[candidate],arena.length)

theorem intern_env_sound (arena next : EnvArena) (candidate : PartialEnv) (claimed : Option Nat) (id : Nat)
    (h : internEnv arena candidate claimed=some (next,id)) :
    next[id]?=some candidate ∧ ∀ i,i<arena.length→next[i]?=arena[i]? := by
  cases claimed with
  | none =>
    cases h
    refine ⟨by simp,?_⟩
    intro i hi
    exact List.getElem?_append_left hi
  | some i =>
    by_cases he : arena[i]?=some candidate
    · simp [internEnv,he] at h
      obtain ⟨hnext,hid⟩ := h
      subst next;subst id
      exact ⟨he,by simp⟩
    · simp [internEnv,he] at h

def sourcePush (arena : EnvArena) (base : Nat) (x : VExpr) (reuse : Option Nat) :
    Option (EnvArena × Nat) := do
  if parseApp ExactEval.pushRust EvalGrammar.pushRust then
    let env ← arena[base]?
    internEnv arena (pushEnv env x) reuse
  else none

theorem source_push_readback (arena next : EnvArena) (base id : Nat) (x : VExpr) (reuse : Option Nat)
    (h : sourcePush arena base x reuse=some (next,id)) :
    ∃ env,arena[base]?=some env ∧ next[id]?=some (pushEnv env x) ∧
      ∀ i,i<arena.length→next[i]?=arena[i]? := by
  simp [sourcePush,source_push,Option.bind_eq_some_iff] at h
  obtain ⟨env,he,hi⟩ := h
  exact ⟨env,he,intern_env_sound _ _ _ _ _ hi⟩

def sourceRead (arena : EnvArena) (id i : Nat) : Option VExpr := do
  if parseApp ExactEval.readRust EvalGrammar.readRust && parseApp ExactEval.getRust EvalGrammar.getRust then
    let env ← arena[id]?
    lookup env i
  else none

theorem source_read_exact (arena : EnvArena) (id i : Nat) (v : VExpr)
    (h : sourceRead arena id i=some v) : ∃ env,arena[id]?=some env ∧ lookup env i=some v := by
  simpa [sourceRead,source_read,source_env_get,Option.bind_eq_some_iff] using h

theorem source_read_unread (env : PartialEnv) (arena : EnvArena) (id i : Nat)
    (h : arena[id]?=some env) (hu : lookup env i=none) : sourceRead arena id i=none := by
  simp [sourceRead,source_read,source_env_get,h,hu]

#print axioms lookup_segment_exact
#print axioms lookup_skip_exact
#print axioms push_values_exact
#print axioms frame_merge_exact
#print axioms frame_partition_exact
#print axioms intern_env_sound
#print axioms source_push_readback
#print axioms source_read_exact
#print axioms source_read_unread
end RustEval
