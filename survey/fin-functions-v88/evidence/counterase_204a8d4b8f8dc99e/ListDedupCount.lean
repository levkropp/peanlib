import ListNodupCount
import Mathlib.Data.List.Dedup
namespace Peanlib.ListDedupCount
set_option linter.style.haveILetI false
open Peanlib.ListNodupCount
theorem elemIff {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : l.elem a=true ↔ a∈l := by
  induction l with
  | nil => exact ⟨fun h=>False.elim (Bool.noConfusion h),fun h=>nomatch h⟩
  | cons b l ih =>
    change ((a==b) || l.elem a)=true ↔ a∈b::l
    by_cases h:a==b
    · rw [h]
      exact ⟨fun _=>(eq_of_beq h).symm ▸ List.Mem.head l,fun _=>rfl⟩
    · have hf:(a==b)=false := by cases e:a==b; rfl; exact False.elim (h e)
      rw [hf]
      constructor
      · intro e; exact List.Mem.tail _ (ih.mp e)
      · intro e; cases e with
        | head => exact False.elim (h (beq_self_eq_true _))
        | tail _ e' => exact ih.mpr e'
def decMemCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : Decidable (a∈l) :=
  @decidable_of_decidable_of_iff (l.elem a=true) (a∈l) (instDecidableEqBool _ _) (elemIff a l)
theorem dedupStep {α:Type u} [DecidableEq α] (a:α) (l:List α) :
    (a::l).dedup=@ite (List α) (a∈l.dedup) (decMemCF a l.dedup) l.dedup (a::l.dedup) := by
  letI := decMemCF a l.dedup
  change (if ∀ b∈l.dedup,a≠b then a::l.dedup else l.dedup)=_
  by_cases hm:a∈l.dedup
  · have hn:¬∀ b∈l.dedup,a≠b := fun h=>h a hm rfl
    rw [if_neg hn,if_pos hm]
  · have hp:∀ b∈l.dedup,a≠b := fun b hb eb=>hm (eb.symm ▸ hb)
    rw [if_pos hp,if_neg hm]
theorem memDedup {α:Type u} [DecidableEq α] (a:α) (l:List α) : a∈l.dedup↔a∈l := by
  induction l generalizing a with
  | nil => exact Iff.rfl
  | cons b l ih =>
    rw [dedupStep]
    letI := decMemCF b l.dedup
    by_cases hm:b∈l.dedup
    · rw [if_pos hm]
      constructor
      · intro h; exact List.Mem.tail _ ((ih a).mp h)
      · intro h; cases h with
        | head => exact hm
        | tail _ h' => exact (ih a).mpr h'
    · rw [if_neg hm]
      constructor
      · intro h; cases h with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ ((ih a).mp h')
      · intro h; cases h with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ ((ih a).mpr h')
theorem dedupNodup {α:Type u} [DecidableEq α] (l:List α) : l.dedup.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons b l ih =>
    rw [dedupStep]
    letI := decMemCF b l.dedup
    by_cases hm:b∈l.dedup
    · rw [if_pos hm]; exact ih
    · rw [if_neg hm]
      exact List.Pairwise.cons (fun a ha e=>hm (e.symm ▸ ha)) ih
theorem countDedup (c:Peanlib.ListBoolCount.Cert) {α:Type u} [DecidableEq α] (l:List α) (a:α) :
    l.dedup.count a=@ite Nat (a∈l) (decMemCF a l) 1 0 := by
  letI := decMemCF a l
  by_cases hm:a∈l
  · exact (oneOfMem c l.dedup a (dedupNodup l) ((memDedup a l).mpr hm)).trans (if_pos hm).symm
  · exact ((countZero c a l.dedup).mpr (fun h=>hm ((memDedup a l).mp h))).trans (if_neg hm).symm
end Peanlib.ListDedupCount
#print axioms Peanlib.ListDedupCount.elemIff
#print axioms Peanlib.ListDedupCount.decMemCF
#print axioms Peanlib.ListDedupCount.dedupStep
#print axioms Peanlib.ListDedupCount.memDedup
#print axioms Peanlib.ListDedupCount.dedupNodup
#print axioms Peanlib.ListDedupCount.countDedup

open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let lev := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `List.instDecidableMemOfLawfulBEq lev) (mkConst `Peanlib.ListDedupCount.decMemCF lev) | throwError "kernel rejected native List memory decision clone"
  IO.println "kernel List membership decision definitional identity"
