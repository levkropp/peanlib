import ArchDraft
import Mathlib.Order.SuccPred.Archimedean
namespace Peanlib.CloudArchUnbounded
open Order Peanlib.SuccPredArchDraft
universe u v
variable {A:Type u} {B:Type v} [Preorder A] [Nonempty A] [Preorder B] {f:A→B}
private theorem unboundedAbove [SuccOrder B] [IsSuccArchimedean B] (next:∀ a:A,∃ a':A, f a<f a') : ¬BddAbove (Set.range f) := by
  rintro ⟨m,hm⟩
  have bound:∀ a:A, f a≤m:=fun a=>hm ⟨a,rfl⟩
  obtain ⟨a0⟩:=(inferInstance : Nonempty A)
  have h:∀ b:B, f a0≤b→∃ a:A,b<f a := by
    intro b hb
    exact recSucc (m:=f a0) (P:=fun b _=>∃ a:A,b<f a) (next a0)
      (fun b _ e=>by
        obtain ⟨a,ha⟩:=e
        obtain ⟨a',ha'⟩:=next a
        exact ⟨a',lt_of_le_of_lt (SuccOrder.succ_le_of_lt ha) ha'⟩) hb
  obtain ⟨a,ha⟩:=h m (bound a0)
  exact (not_le_of_gt ha) (bound a)
private theorem unboundedBelow [PredOrder B] [IsPredArchimedean B] (next:∀ a:A,∃ a':A, f a'<f a) : ¬BddBelow (Set.range f) := by
  rintro ⟨m,hm⟩
  have bound:∀ a:A, m≤f a:=fun a=>hm ⟨a,rfl⟩
  obtain ⟨a0⟩:=(inferInstance : Nonempty A)
  have h:∀ b:B,b≤f a0→∃ a:A,f a<b := by
    intro b hb
    exact recPred (m:=f a0) (P:=fun b _=>∃ a:A,f a<b) (next a0)
      (fun b _ e=>by
        obtain ⟨a,ha⟩:=e
        obtain ⟨a',ha'⟩:=next a
        exact ⟨a',lt_of_lt_of_le ha' (PredOrder.le_pred_of_lt ha)⟩) hb
  obtain ⟨a,ha⟩:=h m (bound a0)
  exact (not_le_of_gt ha) (bound a)
theorem monoAbove [NoMaxOrder A] [SuccOrder B] [IsSuccArchimedean B] (hf:StrictMono f) : ¬BddAbove (Set.range f) :=
  unboundedAbove (fun a=>by obtain ⟨a',ha⟩:=NoMaxOrder.exists_gt a;exact ⟨a',hf ha⟩)
theorem monoBelow [NoMinOrder A] [PredOrder B] [IsPredArchimedean B] (hf:StrictMono f) : ¬BddBelow (Set.range f) :=
  unboundedBelow (fun a=>by obtain ⟨a',ha⟩:=NoMinOrder.exists_lt a;exact ⟨a',hf ha⟩)
theorem antiAbove [NoMinOrder A] [SuccOrder B] [IsSuccArchimedean B] (hf:StrictAnti f) : ¬BddAbove (Set.range f) :=
  unboundedAbove (fun a=>by obtain ⟨a',ha⟩:=NoMinOrder.exists_lt a;exact ⟨a',hf ha⟩)
theorem antiBelow [NoMaxOrder A] [PredOrder B] [IsPredArchimedean B] (hf:StrictAnti f) : ¬BddBelow (Set.range f) :=
  unboundedBelow (fun a=>by obtain ⟨a',ha⟩:=NoMaxOrder.exists_gt a;exact ⟨a',hf ha⟩)
#print axioms monoAbove
#print axioms monoBelow
#print axioms antiAbove
#print axioms antiBelow

section Endpoints
open Function
private theorem iterRightCF {T:Type u} (g:T→T) (n:Nat) (x:T) :
    g^[n.succ] x = g (g^[n] x) :=
  Peanlib.CloudNatCastMapPrime.propagate (fun k=>∀ x:T,g^[k.succ] x=g (g^[k] x))
    (fun _=>rfl) (fun k ih x=>ih (g x)) n x
section Succ
variable {T:Type u} [Nontrivial T] [PartialOrder T] [OrderBot T] [SuccOrder T] [IsSuccArchimedean T]
private theorem succBotNe (a:T) : succ a ≠ ⊥ := by
  intro he
  have hsa:succ a≤a:=by rw [he];exact bot_le
  have hmax:IsMax a:=SuccOrder.max_of_succ_le hsa
  have hab:a≤(⊥:T):=by rw [←he];exact SuccOrder.le_succ a
  have ea:a=(⊥:T):=le_antisymm hab bot_le
  obtain ⟨x,y,hxy⟩:=Nontrivial.exists_pair_ne (α:=T)
  have all:∀ x:T,x=a:=by
    intro x
    have hax:a≤x:=by rw [ea];exact bot_le
    exact le_antisymm (hmax hax) hax
  exact hxy ((all x).trans (all y).symm)
theorem forallSuccNonbot (P:T→Prop) : (∀ i,i≠⊥→P i)↔∀ i,P (succ i) := by
  constructor
  · exact fun h i=>h _ (succBotNe i)
  · intro h i hi
    obtain ⟨k,e⟩:=IsSuccArchimedean.exists_succ_iterate_of_le (bot_le : (⊥:T)≤i)
    cases k with
    | zero=>exact False.elim (hi e.symm)
    | succ k=>exact (iterRightCF succ k (⊥:T) |>.symm.trans e) ▸ h (succ^[k] (⊥:T))
end Succ
section Pred
variable {T:Type u} [Nontrivial T] [PartialOrder T] [OrderTop T] [PredOrder T] [IsPredArchimedean T]
private theorem predTopNe (a:T) : pred a ≠ ⊤ := by
  intro he
  have hap:a≤pred a:=by rw [he];exact le_top
  have hmin:IsMin a:=PredOrder.min_of_le_pred hap
  have hta:(⊤:T)≤a:=by rw [←he];exact PredOrder.pred_le a
  have ea:a=(⊤:T):=le_antisymm le_top hta
  obtain ⟨x,y,hxy⟩:=Nontrivial.exists_pair_ne (α:=T)
  have all:∀ x:T,x=a:=by
    intro x
    have hxa:x≤a:=by rw [ea];exact le_top
    exact le_antisymm hxa (hmin hxa)
  exact hxy ((all x).trans (all y).symm)
theorem forallPredNontop (P:T→Prop) : (∀ i,i≠⊤→P i)↔∀ i,P (pred i) := by
  constructor
  · exact fun h i=>h _ (predTopNe i)
  · intro h i hi
    obtain ⟨k,e⟩:=IsPredArchimedean.exists_pred_iterate_of_le (le_top : i≤(⊤:T))
    cases k with
    | zero=>exact False.elim (hi e.symm)
    | succ k=>exact (iterRightCF pred k (⊤:T) |>.symm.trans e) ▸ h (pred^[k] (⊤:T))
end Pred
end Endpoints
#print axioms forallSuccNonbot
#print axioms forallPredNontop
end Peanlib.CloudArchUnbounded
