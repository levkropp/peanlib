-- Source-only, NOT checked. Immutable list-sort-insert-core Replay and
-- dfa-finite-run GroupedPort. Separate from StateTrajectoryDraft receipt.
import GroupedPort
import Mathlib.Computability.NFA
namespace Peanlib.FiniteNFAPathDraft
open Peanlib.ScopeListSum Peanlib.SeqPrefix
universe u v
private abbrev cert:=Replay.exportedNegative
theorem evalConcat {α:Type u} {σ:Type v} (M:NFA α σ) (S:Set σ) (x:List α) (a:α) :
    M.evalFrom S (x++[a])=M.stepSet (M.evalFrom S x) a :=
  basicFoldlConcatPA (sUnshift cert) M.stepSet S a x
theorem evalAppend {α:Type u} {σ:Type v} (M:NFA α σ) (S:Set σ) (x y:List α) :
    M.evalFrom S (x++y)=M.evalFrom (M.evalFrom S x) y := by
  have p : ∀ n:Nat,n≤y.length →
      M.evalFrom S (x++y.take n)=M.evalFrom (M.evalFrom S x) (y.take n) := by
    intro n
    induction n with
    | zero=>intro _;change M.evalFrom S (x++[])=M.evalFrom S x
            exact congrArg (M.evalFrom S) (Peanlib.DFAFiniteRun.appendNilCF x)
    | succ n ih=>
      intro h
      have hn:n<y.length:=h
      have cut:=basicTakeStepPA (sUnshift cert) y n hn
      rw [cut,←Peanlib.DFAFiniteRun.appendAssocCF,evalConcat,evalConcat,ih (Nat.le_of_lt hn)]
  have h:=p y.length (Nat.le_refl _)
  rw [basicTakeAllCF] at h
  exact h
-- Next define actual stepSet membership as clean existential through pinned
-- iUnion, verify raw defeq. Fold membership finite path:
-- evalFrom S w t iff exists s in S, Nonempty (M.Path s t w).
-- For actual finite path reconstruction use PA word cut and index shift.
-- Reverse path by actual finite reversal, not set extensionality.
theorem appendAccepted {α:Type u} {σ:Type v} (M:NFA α σ) {S:Set σ} {x y:List α} :
    x++y ∈ M.acceptsFrom S ↔ y∈M.acceptsFrom (M.evalFrom S x) := by
  change (∃ t∈M.accept,t∈M.evalFrom S (x++y))↔∃ t∈M.accept,t∈M.evalFrom (M.evalFrom S x) y
  rw [evalAppend M S x y]
theorem evalSnoc {α:Type u} {σ:Type v} (M:NFA α σ) (x:List α) (a:α) :
    M.eval (x++[a])=M.stepSet (M.eval x) a := evalConcat M M.start x a
theorem stepRead {α:Type u} {σ:Type v} (M:NFA α σ) (S:Set σ) (a:α) (s:σ) :
    s∈M.stepSet S a ↔ ∃ t∈S,s∈M.step t a := by
  change s∈(⋃ t∈S, M.step t a) ↔ ∃ t∈S,s∈M.step t a
  exact ⟨fun h=>let ⟨t,e⟩:=Set.mem_iUnion.mp h;let ⟨ht,k⟩:=Set.mem_iUnion.mp e;⟨t,ht,k⟩,fun ⟨t,h,k⟩=>Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨h,k⟩⟩⟩
theorem stepCons {α:Type u} {σ:Type v} (M:NFA α σ) (S:Set σ) (a:α) (x:List α) :
    M.evalFrom S (a::x)=M.evalFrom (M.stepSet S a) x :=
  evalAppend M S [a] x
theorem pathOrigin {α:Type u} {σ:Type v} (M:NFA α σ) {S:Set σ} {t:σ} {x:List α} :
    t∈M.evalFrom S x ↔ ∃ s∈S,Nonempty (M.Path s t x) := by
  induction x generalizing S t with
  | nil=>
    constructor
    · intro h;exact ⟨t,h,⟨.nil t⟩⟩
    · intro ⟨s,hs,⟨p⟩⟩;cases p;exact hs
  | cons a x ih=>
    rw [stepCons M S a x]
    constructor
    · intro h
      obtain ⟨mid,hm,⟨p⟩⟩:=ih.mp h
      obtain ⟨s,hs,he⟩:=(stepRead M S a mid).mp hm
      exact ⟨s,hs,⟨.cons mid s t a x he p⟩⟩
    · intro ⟨s,hs,⟨p⟩⟩
      cases p with
      | cons mid _ _ _ _ he tail =>
        exact ih.mpr ⟨mid,(stepRead M S a mid).mpr ⟨s,hs,he⟩,⟨tail⟩⟩
theorem singletonPath {α:Type u} {σ:Type v} {M:NFA α σ} {s t:σ} {x:List α} :
    t∈M.evalFrom {s} x ↔ Nonempty (M.Path s t x) :=
  ⟨fun h=>let ⟨q,hq,p⟩:=(pathOrigin M).mp h
          have e:q=s:=hq
          e ▸ p,
   fun p=>(pathOrigin M).mpr ⟨s,rfl,p⟩⟩
theorem originState {α:Type u} {σ:Type v} {M:NFA α σ} {s:σ} {S:Set σ} {x:List α} :
    s∈M.evalFrom S x ↔ ∃ t∈S,s∈M.evalFrom {t} x :=
  ⟨fun h=>let ⟨t,ht,p⟩:=(pathOrigin M).mp h
          ⟨t,ht,singletonPath.mpr p⟩,
   fun ⟨t,ht,p⟩=>(pathOrigin M).mpr ⟨t,ht,singletonPath.mp p⟩⟩
theorem acceptedPath {α:Type u} {σ:Type v} {M:NFA α σ} {x:List α} :
    x∈M.accepts ↔ ∃ s∈M.start,∃ t∈M.accept,Nonempty (M.Path s t x) :=
  ⟨fun ⟨t,ht,h⟩=>let ⟨s,hs,p⟩:=(pathOrigin M).mp h
                 ⟨s,hs,t,ht,p⟩,
   fun ⟨s,hs,t,ht,p⟩=>⟨t,ht,(pathOrigin M).mpr ⟨s,hs,p⟩⟩⟩
end Peanlib.FiniteNFAPathDraft
