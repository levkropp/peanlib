import SourceSub
import LevelBridge
namespace RestrictedDependent
open Lean4Lean KernelLevels

theorem sourceSub_cached_sound
    (hc : ∀ l r, cache l = some r → r = instantiateLevel ps ls false l)
    (l : Level) : sourceSub false ps ls cache l = instantiateLevel ps ls false l := by
  have cc : ∀ l, (cache l).getD (instantiateLevel ps ls false l) = instantiateLevel ps ls false l := by
    intro l
    cases hr : cache l with
    | none => rfl
    | some r => exact hc l r hr
  by_cases h : hasParam l = true
  · cases l with
    | zero | mvar => simp [hasParam] at h
    | param p =>
      simp [sourceSub,instantiateLevel,hasParam]
      cases ps.findIdx? (· == p) <;> simp
    | succ a => simpa [sourceSub,h] using cc (.succ a)
    | max a b => simpa [sourceSub,h] using cc (.max a b)
    | imax a b => simpa [sourceSub,h] using cc (.imax a b)
  · have hf : hasParam l = false := by cases hh : hasParam l <;> simp_all
    simp [sourceSub,hf]
    rw [instantiateLevel.eq_def]
    simp [hf]

theorem sourceSub_empty_cache (ps : List Nat) (ls : List Level) (l : Level) :
    sourceSub false ps ls (fun _ => none) l = instantiateLevel ps ls false l :=
  sourceSub_cached_sound (by simp) l

/-- The actual subst_level non-ID branch, with proven cache invariant or empty
cache, refines the dependent declarative universe semantics under every valuation. -/
theorem sourceSub_positional
    (hc : ∀ l r, cache l = some r → r = instantiateLevel (List.range U) (ls.map lower) false l)
    (h : l.WF U) (hlen : ls.length = U) (ns : List Nat) :
    (sourceSub false (List.range U) (ls.map lower) cache (lower l)).eval (vals ns) = (l.inst ls).eval ns := by
  rw [sourceSub_cached_sound hc]
  exact source_level_inst_semantics h hlen ns

theorem sourceSub_identity (h : l.WF 0) (ns : List Nat) :
    (sourceSub true [] [] cache (lower l)).eval (vals ns) = (l.inst []).eval ns := by
  have hi := VLevel.inst_id h
  simp [VLevel.params] at hi
  simp [sourceSub,hi,eval_lower]

#print axioms sourceSub_empty_cache
#print axioms sourceSub_cached_sound
#print axioms sourceSub_positional
#print axioms sourceSub_identity
end RestrictedDependent