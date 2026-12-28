import GroupedPort
import Mathlib.Computability.EpsilonNFA
namespace Peanlib.FiniteEpsilonPath
open Peanlib.ScopeListSum Peanlib.SeqPrefix
universe u v
private abbrev cert:=Replay.exportedNegative
theorem evalConcat {α:Type u} {σ:Type v} (M:εNFA α σ) (S:Set σ) (x:List α) (a:α) :
    M.evalFrom S (x++[a])=M.stepSet (M.evalFrom S x) a :=
  basicFoldlConcatPA (sUnshift cert) M.stepSet (M.εClosure S) a x
theorem evalSnoc {α:Type u} {σ:Type v} (M:εNFA α σ) (x:List α) (a:α) :
    M.eval (x++[a])=M.stepSet (M.eval x) a := evalConcat M M.start x a
theorem stepRead {α:Type u} {σ:Type v} (M:εNFA α σ) (S:Set σ) (a:α) (s:σ) :
    s∈M.stepSet S a ↔ ∃ t∈S,s∈M.εClosure (M.step t a) := by
  change s∈(⋃ t∈S, M.εClosure (M.step t a)) ↔ ∃ t∈S,s∈M.εClosure (M.step t a)
  exact ⟨fun h=>let ⟨t,e⟩:=Set.mem_iUnion.mp h;let ⟨ht,k⟩:=Set.mem_iUnion.mp e;⟨t,ht,k⟩,
    fun ⟨t,h,k⟩=>Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨h,k⟩⟩⟩
theorem closureOrigin {α:Type u} {σ:Type v} (M:εNFA α σ) {S:Set σ} {s:σ} :
    s∈M.εClosure S ↔ ∃ t∈S,s∈M.εClosure {t} := by
  constructor
  · intro h
    induction h with
    | base t ht=>exact ⟨t,ht,.base _ rfl⟩
    | step t r hr _ ih => obtain ⟨k,hk,h⟩:=ih;exact ⟨k,hk,εNFA.εClosure.step t r hr h⟩
  · intro ⟨t,ht,h⟩
    induction h with
    | base s hs => have e:s=t:=hs;exact .base _ (e.symm ▸ ht)
    | step s r hr _ ih=>exact εNFA.εClosure.step s r hr ih
theorem finiteOrigin {α:Type u} {σ:Type v} (M:εNFA α σ) {t:σ} {S:Set σ} {x:List α} :
    t∈M.evalFrom S x ↔ ∃ q∈S,t∈M.evalFrom {q} x := by
  have P:∀ n:Nat,n≤x.length → ∀ t:σ,
      t∈M.evalFrom S (x.take n) ↔ ∃ q∈S,t∈M.evalFrom {q} (x.take n) := by
    intro n
    induction n with
    | zero=>intro _ t;exact closureOrigin M
    | succ n ih=>
      intro hn t
      have lt:n<x.length:=hn
      rw [basicTakeStepPA (sUnshift cert) x n lt,evalConcat M S]
      constructor
      · intro h
        obtain ⟨r,hr,ht⟩:=(stepRead M _ _ t).mp h
        obtain ⟨q,hq,hr'⟩:=(ih (Nat.le_of_lt lt) r).mp hr
        refine ⟨q,hq,?_⟩
        rw [evalConcat M]
        exact (stepRead M _ _ t).mpr ⟨r,hr',ht⟩
      · intro ⟨q,hq,h⟩
        rw [evalConcat M] at h
        obtain ⟨r,hr,ht⟩:=(stepRead M _ _ t).mp h
        exact (stepRead M _ _ t).mpr ⟨r,(ih (Nat.le_of_lt lt) r).mpr ⟨q,hq,hr⟩,ht⟩
  have h:=P x.length (Nat.le_refl _) t
  rw [basicTakeAllCF] at h
  exact h
end Peanlib.FiniteEpsilonPath
