import FiniteSumPort
import Mathlib.Data.Set.Finite.Lattice
namespace Peanlib.CloudFiniteDirectedBounds
open Peanlib.ScopeListSum
universe u v
private def zeroOneFin : Fin 1 := ⟨0,Nat.succ_pos 0⟩
private theorem oneFinEqual (i:Fin 1) : i=zeroOneFin :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
private theorem finiteFamily {A:Type u} [Nonempty A] (r:A→A→Prop)
    (trans:∀ a b c,r a b→ r b c→ r a c) (join:∀ a b,∃ c,r a c∧r b c)
    (n:Nat) : ∀ P:Fin n→A→Prop, (∀ i,∃ b,∀ x,P i x→ r x b) → ∃ b,∀ i x,P i x→ r x b := by
  induction n with
  | zero =>
    intro P _
    obtain ⟨a⟩:=‹Nonempty A›
    exact ⟨a,fun i=>False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | succ n ih =>
    intro P h
    let e:=finSumEquivCF Replay.exportedNegative n 1
    obtain ⟨a,ha⟩:=ih (fun i=>P (e.toFun (.inl i))) (fun i=>h _)
    obtain ⟨b,hb⟩:=h (e.toFun (.inr zeroOneFin))
    obtain ⟨c,hac,hbc⟩:=join a b
    refine ⟨c,?_⟩
    intro i x hx
    have he:=e.right_inv i
    cases d:e.invFun i with
    | inl j =>
      have z:e.toFun (.inl j)=i := (congrArg e.toFun d.symm).trans he
      exact trans x a c (ha j x (z.symm ▸ hx)) hac
    | inr j =>
      have z:e.toFun (.inr zeroOneFin)=i :=
        (congrArg (fun k=>e.toFun (.inr k)) (oneFinEqual j).symm).trans ((congrArg e.toFun d.symm).trans he)
      exact trans x b c (hb x (z.symm ▸ hx)) hbc
private theorem indexedBounds {A:Type u} {I:Type v} [Nonempty A] (r:A→A→Prop)
    (trans:∀ a b c,r a b→ r b c→ r a c) (join:∀ a b,∃ c,r a c∧r b c)
    {s:I→Prop} (h:Finite {i:I//s i}) (P:I→A→Prop)
    (hb:∀ i,s i→∃ b,∀ x,P i x→ r x b) : ∃ b,∀ i,s i→∀ x,P i x→ r x b := by
  cases h with
  | @intro n e =>
    obtain ⟨b,hb'⟩:=finiteFamily r trans join n (fun i=>P (e.invFun i).val)
      (fun i=>hb _ (e.invFun i).property)
    refine ⟨b,?_⟩
    intro i hi x hx
    have eq : (e.invFun (e.toFun ⟨i,hi⟩)).val=i := congrArg Subtype.val (e.left_inv ⟨i,hi⟩)
    exact hb' (e.toFun ⟨i,hi⟩) x (eq.symm ▸ hx)
section Upper
variable {A:Type u} [Preorder A] [IsDirectedOrder A] [Nonempty A] {s:A→Prop}
theorem finiteAbove (h:Finite {x:A//s x}) : ∃ b:A,∀ x,s x→x≤b := by
  obtain ⟨b,hb⟩:=indexedBounds (·≤·) (fun _ _ _=>le_trans) exists_ge_ge h (fun i x=>x=i)
    (fun i _=>⟨i,fun _ e=>e.symm ▸ le_rfl⟩)
  exact ⟨b,fun x hx=>hb x hx x rfl⟩
theorem notAboveInfinite (h:¬∃ b:A,∀ x,s x→x≤b) : ¬Finite {x:A//s x} :=
  fun hf=>h (finiteAbove hf)
theorem unionAbove {I:Type v} {iPred:Set I} {P:I→Set A}
    (H:Finite {i:I//iPred i}) :
    (∃ b:A,∀ x,x∈(⋃ i∈ iPred,P i)→x≤b) ↔
      ∀ i,iPred i→∃ b:A,∀ x,P i x→x≤b := by
  constructor
  · intro ⟨b,hb⟩ i hi
    exact ⟨b,fun x hx=>hb x (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩)⟩
  · intro h
    obtain ⟨b,hb⟩:=indexedBounds (·≤·) (fun _ _ _=>le_trans) exists_ge_ge H P h
    refine ⟨b,?_⟩
    intro x hx
    obtain ⟨i,hm⟩:=Set.mem_iUnion.mp hx
    obtain ⟨hi,hx⟩:=Set.mem_iUnion.mp hm
    exact hb i hi x hx
end Upper
section Lower
variable {A:Type u} [Preorder A] [IsCodirectedOrder A] [Nonempty A] {s:A→Prop}
theorem finiteBelow (h:Finite {x:A//s x}) : ∃ b:A,∀ x,s x→b≤x := by
  obtain ⟨b,hb⟩:=indexedBounds (fun x y:A=>y≤x) (fun _ _ _ h₁ h₂=>le_trans h₂ h₁) exists_le_le h (fun i x=>x=i)
    (fun i _=>⟨i,fun _ e=>e.symm ▸ le_rfl⟩)
  exact ⟨b,fun x hx=>hb x hx x rfl⟩
theorem notBelowInfinite (h:¬∃ b:A,∀ x,s x→b≤x) : ¬Finite {x:A//s x} :=
  fun hf=>h (finiteBelow hf)
theorem unionBelow {I:Type v} {iPred:Set I} {P:I→Set A}
    (H:Finite {i:I//iPred i}) :
    (∃ b:A,∀ x,x∈(⋃ i∈ iPred,P i)→b≤x) ↔
      ∀ i,iPred i→∃ b:A,∀ x,P i x→b≤x := by
  constructor
  · intro ⟨b,hb⟩ i hi
    exact ⟨b,fun x hx=>hb x (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩)⟩
  · intro h
    obtain ⟨b,hb⟩:=indexedBounds (fun x y:A=>y≤x) (fun _ _ _ h₁ h₂=>le_trans h₂ h₁) exists_le_le H P h
    refine ⟨b,?_⟩
    intro x hx
    obtain ⟨i,hm⟩:=Set.mem_iUnion.mp hx
    obtain ⟨hi,hx⟩:=Set.mem_iUnion.mp hm
    exact hb i hi x hx
end Lower
theorem unionAboveExact {A:Type u} {I:Type v} [Preorder A] [IsDirectedOrder A] [Nonempty A]
    {iPred:Set I} {P:I→Set A} (H:Finite {i:I//iPred i}) :
    (∃ b:A,∀ x,x∈(⋃ i∈ iPred,P i)→x≤b) ↔
      ∀ i,iPred i→∃ b:A,∀ x,P i x→x≤b := unionAbove H
theorem unionBelowExact {A:Type u} {I:Type v} [Preorder A] [IsCodirectedOrder A] [Nonempty A]
    {iPred:Set I} {P:I→Set A} (H:Finite {i:I//iPred i}) :
    (∃ b:A,∀ x,x∈(⋃ i∈ iPred,P i)→b≤x) ↔
      ∀ i,iPred i→∃ b:A,∀ x,P i x→b≤x := unionBelow H
#print axioms finiteAbove
#print axioms notAboveInfinite
#print axioms unionAboveExact
#print axioms finiteBelow
#print axioms notBelowInfinite
#print axioms unionBelowExact
end Peanlib.CloudFiniteDirectedBounds
