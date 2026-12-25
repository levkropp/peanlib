import Lean4Lean.Theory.VLevel
import KernelLevels.Right
namespace RestrictedDependent
open Lean4Lean

/-- Renumber source names by their ordered universe parameter positions.
No metavariables in the admitted VLevel representation. -/
def lower : VLevel → KernelLevels.Level
  | .zero => .zero
  | .succ l => .succ (lower l)
  | .max a b => .max (lower a) (lower b)
  | .imax a b => .imax (lower a) (lower b)
  | .param i => .param i

def vals (ns : List Nat) : KernelLevels.Values := ⟨fun i => ns.getD i 0, fun _ => 0⟩

theorem eval_lower (l : VLevel) (ns : List Nat) :
    (lower l).eval (vals ns) = l.eval ns := by
  induction l with
  | zero | param => rfl
  | succ a ih => simp [lower,KernelLevels.Level.eval,VLevel.eval,ih]
  | max a b ia ib => simp [lower,KernelLevels.Level.eval,VLevel.eval,ia,ib]
  | imax a b ia ib =>
    simp [lower,KernelLevels.Level.eval,VLevel.eval,Lean.Nat.imax,ia,ib]

theorem eval_lower_wf (h : l.WF U)
    (he : ∀ i, i < U → rho.param i = ns.getD i 0) :
    (lower l).eval rho = l.eval ns := by
  induction l with
  | zero => rfl
  | param i => exact he i h
  | succ a ih => simp [lower,KernelLevels.Level.eval,VLevel.eval,ih h]
  | max a b ia ib => simp [lower,KernelLevels.Level.eval,VLevel.eval,ia h.1,ib h.2]
  | imax a b ia ib => simp [lower,KernelLevels.Level.eval,VLevel.eval,Lean.Nat.imax,ia h.1,ib h.2]

theorem range_findIdx (hi : i < U) :
    (List.range U).findIdx? (· == i) = some i := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp
  · intro j hj
    simp [Nat.ne_of_lt hj]

/-- Upstream's already formally proved semantic level instantiation (actual
level.rs model) matches Lean4Lean's positional substitution on all well-formed
universe levels, after parameter renumbering, for every universe assignment.
This includes max/imax simplifications, not mere syntactic substitution. -/
theorem source_level_inst_semantics (h : l.WF U) (hlen : ls.length = U) (ns : List Nat) :
    (KernelLevels.instantiateLevel (List.range U) (ls.map lower) false (lower l)).eval (vals ns)
      = (l.inst ls).eval ns := by
  rw [KernelLevels.instantiateLevel_right]
  rw [VLevel.eval_inst]
  apply eval_lower_wf h
  intro i hi
  simp only [KernelLevels.Values.withParams,range_findIdx hi, List.getElem?_map]
  have hi' : i < ls.length := by simpa [hlen] using hi
  rw [List.getElem?_eq_getElem hi']
  simp [eval_lower,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi']

#print axioms eval_lower
#print axioms eval_lower_wf
#print axioms range_findIdx
#print axioms source_level_inst_semantics
end RestrictedDependent