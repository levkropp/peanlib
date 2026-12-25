import ClosureSupport
namespace SleanCacheRefinement
open Lean4Lean SleanIota
/-- Mathematical unbounded version of source support_by_parts:
    App ORs its children, Lam/Pi OR domains with body >> 1. -/
def support : VExpr → Nat
 | .bvar i => 2^i
 | .app f a => support f ||| support a
 | .lam A b | .forallE A b => support A ||| (support b >>> 1)
 | _ => 0
theorem support_exact (e : VExpr) (i : Nat) :
    (support e).testBit i = true ↔ Reads e i := by
  induction e generalizing i with
  | bvar n =>
    simp [support,Nat.testBit_two_pow]
    exact ⟨fun h => h ▸ Reads.bvar,fun h => by cases h; rfl⟩
  | sort l =>
    simp [support]; intro h; cases h
  | const n ls =>
    simp [support]; intro h; cases h
  | app f a ihf iha =>
    simp only [support,Nat.testBit_or,Bool.or_eq_true,ihf,iha]
    exact ⟨fun h => h.elim Reads.appL Reads.appR,fun h => by cases h with | appL h => exact Or.inl h | appR h => exact Or.inr h⟩
  | lam A b ihA ihb =>
    simp only [support,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true,ihA,ihb]
    rw [Nat.add_comm 1 i]
    exact ⟨fun h => h.elim Reads.lamDom Reads.lamBody,fun h => by cases h with | lamDom h => exact Or.inl h | lamBody h => exact Or.inr h⟩
  | forallE A b ihA ihb =>
    simp only [support,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true,ihA,ihb]
    rw [Nat.add_comm 1 i]
    exact ⟨fun h => h.elim Reads.piDom Reads.piBody,fun h => by cases h with | piDom h => exact Or.inl h | piBody h => exact Or.inr h⟩
/-- A placeholder value is irrelevant when support says a slot is unread. -/
def trim (e : VExpr) (s : VExpr.Subst) (unread : VExpr) : VExpr.Subst :=
  fun i => if (support e).testBit i then s i else unread
theorem trim_exact (e : VExpr) (s : VExpr.Subst) (unread : VExpr) :
    e.subst (trim e s unread) = e.subst s := by
  apply subst_reads_agree
  intro i hi
  simp [trim,(support_exact e i).mpr hi]
/-- Source eval_node's EMPTY substitution is safe if the complete exact
    support is zero. No claim that unchecked concrete node flags are true. -/
theorem closed_eval_exact (e : VExpr) (s : VExpr.Subst) (h : support e = 0) :
    e.subst s = e := by
  apply closed_empty_readback
  intro i hi
  have hb := (support_exact e i).mpr hi
  simp [h] at hb
end SleanCacheRefinement
#print axioms SleanCacheRefinement.support_exact
#print axioms SleanCacheRefinement.trim_exact
#print axioms SleanCacheRefinement.closed_eval_exact

