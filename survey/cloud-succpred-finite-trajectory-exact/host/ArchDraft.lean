-- Independently stock-checked finite trajectories; only the seven listed exact sources receive credit.
import CastMapPrimePort
import Mathlib.Order.SuccPred.Relation
namespace Peanlib.SuccPredArchDraft
open Function Order Relation Set
universe u v
set_option linter.unusedVariables false
private theorem pathInd (P : Nat → Prop) (z : P 0) (s : ∀ k,P k→P (k+1)) (n : Nat) : P n :=
  Peanlib.CloudNatCastMapPrime.propagate P z s n

private theorem itRight {α:Type u} (f:α→α) (n:Nat) (x:α) :
    f^[n.succ] x = f (f^[n] x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>exact ih (f x)
private theorem itAdd {α:Type u} (f:α→α) (m n:Nat) (x:α) :
    f^[m+n] x = f^[m] (f^[n] x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>exact ih (f x)
-- Generic finite iteration, preserving the supplied target carrier.  All
-- uses of pathInd are PA-certified propagation along a genuinely finite
-- Nat index prefix, not a PA claim about arbitrary elements of the carrier.
theorem iterateLE {α : Type u} [Preorder α] (f : α → α) (h : ∀ x,x≤f x) (x : α) (n : Nat) :
    x≤f^[n] x :=
  pathInd (fun k=>x≤f^[k] x) le_rfl (fun k hk=>by rw [itRight];exact le_trans hk (h _)) n
theorem iterateGE {α : Type u} [Preorder α] (f : α → α) (h : ∀ x,f x≤x) (x : α) (n : Nat) :
    f^[n] x≤x :=
  pathInd (fun k=>f^[k] x≤x) le_rfl (fun k hk=>by rw [itRight];exact le_trans (h _) hk) n

theorem iterateIntervalLE {α : Type u} [Preorder α] (f : α→α) (h:∀ x,x≤f x)
    (x:α) {m n:Nat} (hmn:m≤n) : f^[m] x≤f^[n] x := by
  obtain ⟨d,e⟩:=Nat.le.dest hmn
  rw [←e,Nat.add_comm m d,itAdd]
  exact iterateLE f h (f^[m] x) d
theorem iterateIntervalGE {α : Type u} [Preorder α] (f : α→α) (h:∀ x,f x≤x)
    (x:α) {m n:Nat} (hmn:m≤n) : f^[n] x≤f^[m] x := by
  obtain ⟨d,e⟩:=Nat.le.dest hmn
  rw [←e,Nat.add_comm m d,itAdd]
  exact iterateGE f h (f^[m] x) d

section Succ
variable {α : Type u} [Preorder α] [SuccOrder α] [IsSuccArchimedean α]
variable {a b : α}
theorem existsSuccIff : (∃ n,succ^[n] a=b) ↔ a≤b :=
  ⟨fun ⟨n,e⟩=>e ▸ iterateLE succ SuccOrder.le_succ a n,
   IsSuccArchimedean.exists_succ_iterate_of_le⟩
theorem recSucc {m : α} {P : ∀ n,m≤n→Prop} (z : P m le_rfl)
    (step : ∀ n (h:m≤n), P n h→P (succ n) (le_trans h (SuccOrder.le_succ _)))
    ⦃n : α⦄ (h:m≤n) : P n h := by
  obtain ⟨k,e⟩:=IsSuccArchimedean.exists_succ_iterate_of_le h
  subst n
  refine pathInd (fun k=>∀ h:m≤succ^[k] m,P (succ^[k] m) h) (fun _=>z) ?_ k h
  intro j ih hj
  revert hj
  rw [itRight]
  intro hj
  exact step _ (iterateLE succ SuccOrder.le_succ m j) (ih _)
theorem recIffSucc {p : α→Prop} (hs:∀ a,p a↔p (succ a)) {a b:α} (h:a≤b) :
    p a↔p b :=
  recSucc (P:=fun n _=>p a↔p n) Iff.rfl (fun n _ ih=>ih.trans (hs n)) h
theorem commonLower {r v₁ v₂:α} (h₁:r≤v₁) (h₂:r≤v₂) : v₁≤v₂∨v₂≤v₁ := by
  obtain ⟨n,en⟩:=IsSuccArchimedean.exists_succ_iterate_of_le h₁
  obtain ⟨m,em⟩:=IsSuccArchimedean.exists_succ_iterate_of_le h₂
  subst v₁; subst v₂
  exact (Nat.le_total n m).elim
    (fun h=>Or.inl (iterateIntervalLE succ SuccOrder.le_succ r h))
    (fun h=>Or.inr (iterateIntervalLE succ SuccOrder.le_succ r h))
end Succ

section Pred
variable {α : Type u} [Preorder α] [PredOrder α] [IsPredArchimedean α]
variable {a b:α}
theorem existsPredIff : (∃ n,pred^[n] a=b) ↔ b≤a :=
  ⟨fun ⟨n,e⟩=>e ▸ iterateGE pred PredOrder.pred_le a n,
   IsPredArchimedean.exists_pred_iterate_of_le⟩
theorem recPred {m : α} {P : ∀ n,n≤m→Prop} (z : P m le_rfl)
    (step : ∀ n (h:n≤m),P n h→P (pred n) (le_trans (PredOrder.pred_le _) h))
    ⦃n:α⦄ (h:n≤m) : P n h := by
  obtain ⟨k,e⟩:=IsPredArchimedean.exists_pred_iterate_of_le h
  subst n
  refine pathInd (fun k=>∀ h:pred^[k] m≤m,P (pred^[k] m) h) (fun _=>z) ?_ k h
  intro j ih hj
  revert hj
  rw [itRight]
  intro hj
  exact step _ (iterateGE pred PredOrder.pred_le m j) (ih _)
theorem commonUpper {r v₁ v₂:α} (h₁:v₁≤r) (h₂:v₂≤r) : v₁≤v₂∨v₂≤v₁ := by
  obtain ⟨n,en⟩:=IsPredArchimedean.exists_pred_iterate_of_le h₁
  obtain ⟨m,em⟩:=IsPredArchimedean.exists_pred_iterate_of_le h₂
  subst v₁; subst v₂
  exact (Nat.le_total n m).elim
    (fun h=>Or.inr (iterateIntervalGE pred PredOrder.pred_le r h))
    (fun h=>Or.inl (iterateIntervalGE pred PredOrder.pred_le r h))
end Pred

section Linear
variable {α : Type u} [ord : LinearOrder α]
local instance (priority := 2000) cleanPartial : PartialOrder α := ord.toPartialOrder
local instance (priority := 2000) cleanPre : Preorder α := ord.toPartialOrder.toPreorder
local instance (priority := 2000) cleanLE : LE α := ord.toPartialOrder.toPreorder.toLE
local instance (priority := 2000) cleanLT : LT α := ord.toPartialOrder.toPreorder.toLT
variable [SuccOrder α] [IsSuccArchimedean α]
theorem recLinear {p:α→Prop} (hsucc:∀ a,p a↔p (succ a)) (a b:α) : p a↔p b :=
  (ord.le_total a b).elim (recIffSucc hsucc) (fun h=>(recIffSucc hsucc h).symm)
end Linear

section Bot
variable {α:Type u} [Preorder α] [OrderBot α] [SuccOrder α] [IsSuccArchimedean α]
theorem recBot (p:α→Prop) (hbot:p ⊥) (hsucc:∀ a,p a→p (succ a)) (a:α) : p a :=
  recSucc (m:=⊥) (P:=fun n _=>p n) hbot (fun x _ h=>hsucc x h) (bot_le:a≥⊥)
end Bot
end Peanlib.SuccPredArchDraft

#print axioms Peanlib.SuccPredArchDraft.existsSuccIff
#print axioms Peanlib.SuccPredArchDraft.existsPredIff
#print axioms Peanlib.SuccPredArchDraft.recSucc
#print axioms Peanlib.SuccPredArchDraft.recIffSucc
#print axioms Peanlib.SuccPredArchDraft.commonLower
#print axioms Peanlib.SuccPredArchDraft.recLinear
#print axioms Peanlib.SuccPredArchDraft.recBot
