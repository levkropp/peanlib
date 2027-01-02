import FiniteSumPort
import Mathlib.Data.Finite.Set
namespace Peanlib.CloudFinitePreimage
open Peanlib.ScopeListSum
universe u v w
private def finOneZero : Fin 1 := ⟨0,Nat.succ_pos 0⟩
private theorem finOneSame (i:Fin 1) : i=finOneZero :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
private theorem chooseFinite {A:Sort u} (n:Nat) :
    ∀ (P:Fin n→A→Prop), (∀ i,∃ a,P i a) → ∃ g:Fin n→A,∀ i,P i (g i) := by
  induction n with
  | zero =>
    intro P _
    exact ⟨fun i=>False.elim (Nat.not_lt_zero _ i.isLt),fun i=>False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | succ n ih =>
    intro P h
    let e := finSumEquivCF Replay.exportedNegative n 1
    obtain ⟨x,hx⟩:=h (e.toFun (.inr finOneZero))
    obtain ⟨f,hf⟩:=ih (fun i a=>P (e.toFun (.inl i)) a) (fun i=>h _)
    let g:Fin (n+1)→A := fun i=>match e.invFun i with
      | .inl j=>f j
      | .inr _=>x
    refine ⟨g,?_⟩
    intro i
    have e' := e.right_inv i
    cases c:e.invFun i with
    | inl j =>
      have z:e.toFun (.inl j)=i := (congrArg e.toFun c.symm).trans e'
      change P i (match e.invFun i with | .inl k=>f k | .inr _=>x)
      rw [c];exact z ▸ hf j
    | inr j =>
      have z:e.toFun (.inr finOneZero)=i :=
        (congrArg (fun k=>e.toFun (.inr k)) (finOneSame j).symm).trans ((congrArg e.toFun c.symm).trans e')
      change P i (match e.invFun i with | .inl k=>f k | .inr _=>x)
      rw [c];exact z ▸ hx
theorem finitePreimage {A:Sort u} {B:Sort v} (f:A→B)
    (hinj:Function.Injective f) (hsurj:∀ b:B,∃ a:A,f a=b) (h:Finite B) : Finite A := by
  cases h with
  | @intro n e =>
    obtain ⟨g,hg⟩:=chooseFinite n (fun i a=>f a=e.invFun i) (fun i=>hsurj _)
    refine ⟨⟨fun a=>e.toFun (f a),g,?_,?_⟩⟩
    · intro a
      exact hinj ((hg (e.toFun (f a))).trans (e.left_inv (f a)))
    · intro i
      exact (congrArg e.toFun (hg i)).trans (e.right_inv i)
theorem finiteRange {A:Type u} {I:Sort v} {f:I→A} (hf:Function.Injective f)
    [h:Finite {x:A // ∃ i:I,f i=x}] : Finite I := by
  let F:I→{x:A // ∃ i:I,f i=x}:=fun i=>⟨f i,⟨i,rfl⟩⟩
  refine finitePreimage F (fun {_ _} q=>hf (congrArg Subtype.val q)) ?_ h
  intro ⟨x,i,hi⟩
  exact ⟨i,Subtype.ext hi⟩
theorem finiteImage {A:Type u} {B:Type v} (s:A→Prop) {f:A→B}
    (h:∀ ⦃a:A⦄,s a→∀ ⦃b:A⦄,s b→f a=f b→a=b)
    [hf:Finite {b:B // ∃ a:A,s a ∧ f a=b}] : Finite {a:A // s a} := by
  let F:{a:A // s a}→{b:B // ∃ a:A,s a∧f a=b} :=
    fun a=>⟨f a.val,⟨a.val,a.property,rfl⟩⟩
  refine finitePreimage F ?_ ?_ hf
  · intro a b e
    exact Subtype.ext (h a.property b.property (congrArg Subtype.val e))
  · intro ⟨b,a,ha,e⟩
    exact ⟨⟨a,ha⟩,Subtype.ext e⟩
#print axioms finitePreimage
#print axioms finiteRange
#print axioms finiteImage
end Peanlib.CloudFinitePreimage
