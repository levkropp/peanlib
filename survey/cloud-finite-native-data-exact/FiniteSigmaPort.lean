import FiniteSumPort
import Mathlib.Data.Finite.Sigma
namespace Peanlib.CloudFiniteSigma
open Peanlib.CloudFiniteSum
universe u v w
private theorem transportFinite {A:Sort u} {B:Sort v} (h:Finite A) (e:B≃A) : Finite B := by
  cases h with
  | @intro m f =>
    exact ⟨⟨fun x=>f.toFun (e.toFun x),fun i=>e.invFun (f.invFun i),
      fun x=>(congrArg e.invFun (f.left_inv (e.toFun x))).trans (e.left_inv x),
      fun i=>(congrArg f.toFun (e.right_inv (f.invFun i))).trans (f.right_inv i)⟩⟩
private def splitDep {n:Nat} (P:Fin (n+1)→Sort u) :
    (Σ' i, P i) ≃ PSum (P (fzero n)) (Σ' i:Fin n,P i.succ) where
  toFun x := finCasesCF (motive:=fun i=>P i → PSum (P (fzero n)) (Σ' i:Fin n,P i.succ))
    (fun y=>.inl y) (fun i y=>.inr ⟨i,y⟩) x.fst x.snd
  invFun
    | .inl y => ⟨fzero n,y⟩
    | .inr ⟨i,y⟩ => ⟨i.succ,y⟩
  left_inv := by
    intro x
    obtain ⟨i,y⟩:=x
    revert y
    refine finCasesCF (motive:=fun i=>∀ y:P i, ((fun t:PSum (P (fzero n)) (Σ' j:Fin n,P j.succ)=>match t with | .inl q=>⟨fzero n,q⟩ | .inr ⟨j,q⟩=>⟨j.succ,q⟩) (finCasesCF (motive:=fun j=>P j→PSum (P (fzero n)) (Σ' k:Fin n,P k.succ)) (fun q=>.inl q) (fun j q=>.inr ⟨j,q⟩) i y):(Σ' j,P j))=⟨i,y⟩) ?_ ?_ i
    · intro y;rfl
    · intro j y;rfl
  right_inv := by
    intro x
    cases x with
    | inl y =>rfl
    | inr y=>cases y;rfl
private theorem finiteIndexed (n:Nat) : ∀ (P:Fin n→Sort u), (∀ i,Finite (P i)) → Finite (Σ' i,P i) := by
  induction n with
  | zero =>
    intro P _
    exact @Finite.intro _ 0 ⟨fun x=>x.fst,fun i=>False.elim (Nat.not_lt_zero _ i.isLt),
      fun x=>False.elim (Nat.not_lt_zero _ x.fst.isLt),fun i=>False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | succ n ih =>
    intro P h
    have tail := ih (fun i=>P i.succ) (fun i=>h i.succ)
    exact transportFinite (@finitePSum (P (fzero n)) (Σ' i:Fin n,P i.succ) (h _) tail) (splitDep P)
private def reindexPSigma {A:Sort u} {n:Nat} (e:A≃Fin n) (P:A→Sort v) :
    (Σ' a,P a) ≃ (Σ' i:Fin n,P (e.invFun i)) where
  toFun x := ⟨e.toFun x.fst,(e.left_inv x.fst).symm ▸ x.snd⟩
  invFun x := ⟨e.invFun x.fst,x.snd⟩
  left_inv := by
    intro ⟨a,y⟩
    apply PSigma.ext (e.left_inv a)
    exact eqRec_heq _ _
  right_inv := by
    intro ⟨i,y⟩
    apply PSigma.ext (e.right_inv i)
    exact eqRec_heq _ _
theorem finiteDependentPSigma {A:Sort u} {P:A→Sort v} [hf:Finite A] [h:∀ a,Finite (P a)] :
    Finite (Σ' a,P a) := by
  cases hf with
  | @intro n e =>
    exact transportFinite (finiteIndexed n (fun i=>P (e.invFun i)) (fun i=>h _)) (reindexPSigma e P)
private def sigmaToPSigma {A:Type u} (P:A→Type v) : (Σ a,P a) ≃ (Σ' a,P a) where
  toFun x := ⟨x.fst,x.snd⟩
  invFun x := ⟨x.fst,x.snd⟩
  left_inv := by intro x;cases x;rfl
  right_inv := by intro x;cases x;rfl
theorem finiteDependentSigma {A:Type u} {P:A→Type v} [Finite A] [∀ a,Finite (P a)] :
    Finite (Σ a,P a) :=
  transportFinite (finiteDependentPSigma (P:=P)) (sigmaToPSigma P)
#print axioms finiteDependentPSigma
#print axioms finiteDependentSigma
end Peanlib.CloudFiniteSigma
