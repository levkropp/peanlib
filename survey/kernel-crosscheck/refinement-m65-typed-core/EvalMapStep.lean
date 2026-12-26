import EvalMap
namespace RustMemo
open Lean4Lean RustEval RustApp
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
def physStep (db : EvalDb) (p : PhysicalEval) (most : Nat) (k : EvalKey) :
    Option (VExpr × PhysicalEval) :=
  if parseApp ExactEvalMemo.nodeRust EvalMemoGrammar.nodeRust &&
    parseApp ExactEvalMemo.slowRust EvalMemoGrammar.slowRust then
    (selectKey db k).bind fun (q,bypass)=>
      if bypass then (evalExpected db q).map fun out=>(out,p)
      else match evalDirectRead p.direct q with
        | some out => some (out,p)
        | none => physSlow db p most q
  else none

theorem phys_step_sound (db : EvalDb) (p next : PhysicalEval) (most : Nat) (k : EvalKey) (out : VExpr)
    (v : PhysicalValid db p) (h : physStep db p most k=some (out,next)) :
    evalExpected db k=some out ∧ PhysicalValid db next := by
  simp only [physStep,source_eval_node,source_eval_slow,Bool.and_self,↓reduceIte] at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨q,bypass⟩,hq,hh⟩ := h
  rw [←select_key_semantic _ _ _ _ hq]
  cases bypass with
  | true =>
    change (evalExpected db q).map (fun r=>(r,p))=some (out,next) at hh
    rw [Option.map_eq_some_iff] at hh
    obtain ⟨r,hr,hpair⟩ := hh
    cases hpair
    exact ⟨hr,v⟩
  | false =>
    change (match evalDirectRead p.direct q with
      | some r=>some (r,p)
      | none=>physSlow db p most q)=some (out,next) at hh
    cases hr : evalDirectRead p.direct q with
    | some r =>
      rw [hr] at hh
      cases hh
      exact ⟨direct_read_sound _ _ _ _ v.1 hr,v⟩
    | none =>
      rw [hr] at hh
      exact phys_slow_sound _ _ _ _ _ _ v hh

def physReset (p : PhysicalEval) (keep : Nat) : Option PhysicalEval :=
  (sourceReset p.persistent keep).map fun m=>⟨evalClear p.direct,m⟩

theorem phys_reset_valid (db other : EvalDb) (p next : PhysicalEval) (keep : Nat)
    (v : PhysicalValid db p) (h : physReset p keep=some next) : PhysicalValid other next := by
  unfold physReset at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨m,hm,hpair⟩ := h
  cases hpair
  exact ⟨eval_clear_reuse _ _ _ v.1,physical_eval_memo_reset _ _ _ _ _ v.2 hm⟩

inductive PhysicalReach : EvalDb→PhysicalEval→Prop where
  | empty (db bits) : PhysicalReach db (physEmpty bits)
  | step {db p next most k out} :
      PhysicalReach db p→physStep db p most k=some (out,next)→PhysicalReach db next
  | reset {db other p next keep} :
      PhysicalReach db p→physReset p keep=some next→PhysicalReach other next

theorem phys_reachable_valid (db : EvalDb) (p : PhysicalEval) (r : PhysicalReach db p) :
    PhysicalValid db p := by
  induction r with
  | empty => exact phys_empty_valid _ _
  | step _ h ih => exact (phys_step_sound _ _ _ _ _ _ ih h).2
  | reset _ h ih => exact phys_reset_valid _ _ _ _ _ ih h

theorem phys_reachable_sound (db : EvalDb) (p next : PhysicalEval) (most : Nat) (k : EvalKey) (out : VExpr)
    (r : PhysicalReach db p) (h : physStep db p most k=some (out,next)) :
    evalExpected db k=some out ∧ PhysicalReach db next :=
  ⟨(phys_step_sound _ _ _ _ _ _ (phys_reachable_valid _ _ r) h).1,.step r h⟩

#print axioms phys_step_sound
#print axioms phys_reset_valid
#print axioms phys_reachable_valid
#print axioms phys_reachable_sound
end RustMemo
