import EnvModel
namespace RestrictedDependent
open Lean4Lean

/-- Fast source run read is exactly de Bruijn indexing of its represented used
prefix. No claim about frame/sparse paths or unsafe Rust array bounds. -/
theorem runRead_exact (h : validRun r) (i : Nat) :
    runRead r i = (repRun r)[i]? := by
  unfold runRead repRun validRun at *
  rw [h]
  cases i with
  | zero => simp
  | succ i =>
    by_cases hi : i < r.slots.length
    · simp [hi]
    · simp [hi]

theorem pushRun_valid (h : validRun r) : validRun (pushRun r x) := by
  simp [validRun,pushRun] at *
  omega

theorem pushRun_rep (r : Run) (x : VExpr) : repRun (pushRun r x) = x :: repRun r := rfl

theorem pushRun_read_zero (h : validRun r) : runRead (pushRun r x) 0 = some x := by
  rw [runRead_exact (pushRun_valid h),pushRun_rep]
  rfl

theorem pushRun_read_succ (h : validRun r) (i : Nat) :
    runRead (pushRun r x) (i+1) = runRead r i := by
  rw [runRead_exact (pushRun_valid h),pushRun_rep,runRead_exact h]
  rfl

/-- Actual fixed array ENV_RUN=6: source copies four old run slots behind
the previous head. If this push does not collapse to a frame, its used prefix
is exactly the previous head and all previously used slots. -/
theorem actual_slots_projection (hpos : 0 < depth) (hnocollapse : depth+1 ≤ 6) :
    (rawPushSlots head slots).take depth = head :: slots.take (depth-1) := by
  rw [rawPushSlots,List.take_cons hpos,List.take_take,Nat.min_eq_left (by omega)]

/-- The original evaluator's ordinary Pi closure branch pushes x then evaluates
body. Once actual environment/readback refinement establishes simultaneous
substitution, this discharges the dependent codomain instantiation algebra.
No nondependent approximation of B here. -/
theorem closureInst_sound (sigma : VExpr.Subst) (body x : VExpr) :
    (body.subst sigma.lift).inst x = closureInst sigma body x :=
  VExpr.inst_lift_cons

theorem closureInst_universe_sound (sigma : VExpr.Subst) (body x : VExpr) (ls : List VLevel) :
    ((body.instL ls).subst sigma.lift).inst x =
      closureInst sigma (body.instL ls) x :=
  closureInst_sound ..

#print axioms runRead_exact
#print axioms pushRun_valid
#print axioms pushRun_rep
#print axioms pushRun_read_zero
#print axioms pushRun_read_succ
#print axioms actual_slots_projection
#print axioms closureInst_sound
#print axioms closureInst_universe_sound
end RestrictedDependent