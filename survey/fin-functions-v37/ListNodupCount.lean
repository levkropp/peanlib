import ListBoolCount
import Mathlib.Data.List.Nodup
namespace Peanlib.ListNodupCount
open Peanlib.FinTableBase
open Peanlib.ListBoolCount
open Peanlib.NatCountExtra hiding Cert
theorem countZero (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : l.count a=0↔a∉l := by
  change l.countP (fun b=>b==a)=0↔a∉l
  constructor
  · intro hz hm
    exact realizeExtreme c (fun b=>b==a) l fun x y t ex=>ex (fun _ fx=>fx (fun law _=>by
      obtain ⟨i,hi,e⟩:=originRead (fun b=>b==a) l a hm
      have h0:=law hz i ((nLtIff _ _).mpr hi)
      have h1:=Eq.mp (congrArg (Cell x y i) (e.trans (if_pos (beq_self_eq_true a)))) (t i ((nLtIff _ _).mpr hi))
      exact Nat.noConfusion (cellUnique h0 h1)))
  · intro hm
    apply Decidable.byContradiction
    intro no
    exact realizeExtreme c (fun b=>b==a) l fun x y t ex=>ex (fun _ fx=>fx (fun _ law=>no (law (fun i hi=>by
      obtain ⟨b,hb,e⟩:=readOrigin (fun b=>b==a) l i ((nLtIff _ _).mp hi)
      have hn : (b==a)≠true := fun h=>hm ((eq_of_beq h) ▸ hb)
      exact Eq.mp (congrArg (Cell x y i) (e.trans (if_neg hn))) (t i hi)))))
theorem countStep {α:Type u} [BEq α] (a b:α) (l:List α) :
    (b::l).count a=(if b==a then 1 else 0)+l.count a := by
  change (b::l).countP (fun x=>x==a)=_
  exact (countTally (fun x=>x==a) (b::l)).trans ((tallyCons (fun x=>x==a) b l l.length).trans (congrArg (Nat.add (bit (fun x=>x==a) b)) (countTally (fun x=>x==a) l).symm))
theorem lower (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) (h:a∈l) : 1≤l.count a :=
  Nat.pos_of_ne_zero (fun hz=>(countZero c a l).mp hz h)
theorem nodupBound (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (h:l.Nodup) : ∀ a,l.count a≤1 := by
  induction l with
  | nil => intro a; exact Nat.zero_le _
  | cons b l ih =>
    cases h with
    | cons hn hl =>
      intro a
      rw [countStep]
      by_cases e:b==a
      · have be : b=a := eq_of_beq e
        have hm:a∉l := fun h=>hn a h be
        rw [if_pos e,(countZero c a l).mpr hm]
      · rw [if_neg e,Nat.zero_add]
        exact ih hl a
theorem boundNodup (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (h:∀ a,l.count a≤1) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons b l ih =>
    apply List.Pairwise.cons
    · intro a ha e
      have hl := lower c b l (e.symm ▸ ha)
      have hb:=h b
      rw [countStep,if_pos (beq_self_eq_true b)] at hb
      exact Nat.not_succ_le_self 1 (Nat.le_trans (Nat.add_le_add_left hl 1) hb)
    · apply ih
      intro a
      have hb:=h a
      rw [countStep] at hb
      exact Nat.le_trans (Nat.le_add_left _ _) hb
theorem nodupIff (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) : l.Nodup↔∀ a,l.count a≤1 :=
  ⟨nodupBound c l,boundNodup c l⟩
theorem memOrNot {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : a∈l ∨ a∉l := by
  induction l with
  | nil => exact Or.inr fun h=>nomatch h
  | cons b l ih =>
    by_cases he:b==a
    · exact Or.inl ((eq_of_beq he) ▸ List.Mem.head l)
    · cases ih with
      | inl hm => exact Or.inl (List.Mem.tail _ hm)
      | inr hm =>
        apply Or.inr
        intro h
        cases h with
        | head => exact he (beq_self_eq_true _)
        | tail _ h'=>exact hm h'
theorem nodupOne (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) : l.Nodup↔∀ a∈l,l.count a=1 := by
  constructor
  · intro h a ha; exact Nat.le_antisymm (nodupBound c l h a) (lower c a l ha)
  · intro h
    apply boundNodup c l
    intro a
    cases memOrNot a l with
    | inl hm => exact Nat.le_of_eq (h a hm)
    | inr hm => exact Nat.le_trans (Nat.le_of_eq ((countZero c a l).mpr hm)) (Nat.zero_le _)
theorem oneOfMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (h:l.Nodup) (ha:a∈l) : l.count a=1 :=
  (nodupOne c l).mp h a ha
end Peanlib.ListNodupCount
#print axioms Peanlib.ListNodupCount.countZero
#print axioms Peanlib.ListNodupCount.countStep
#print axioms Peanlib.ListNodupCount.lower
#print axioms Peanlib.ListNodupCount.nodupBound
#print axioms Peanlib.ListNodupCount.boundNodup
#print axioms Peanlib.ListNodupCount.nodupIff
#print axioms Peanlib.ListNodupCount.memOrNot
#print axioms Peanlib.ListNodupCount.nodupOne
#print axioms Peanlib.ListNodupCount.oneOfMem

namespace Peanlib.ListNodupCount
theorem getOrigin {α:Type u} (l:List α) (i:Fin l.length) : l.get i∈l := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons b l ih =>
    obtain ⟨k,hk⟩:=i
    cases k with
    | zero => exact List.Mem.head _
    | succ k => exact List.Mem.tail _ (ih ⟨k,Nat.lt_of_succ_lt_succ hk⟩)
theorem memIndex {α:Type u} (l:List α) (a:α) (h:a∈l) : ∃ i:Fin l.length,l.get i=a := by
  induction h with
  | head l => exact ⟨⟨0,Nat.succ_pos _⟩,rfl⟩
  | tail b h ih =>
    obtain ⟨i,e⟩:=ih
    exact ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,e⟩
theorem nodupInjective {α:Type u} (l:List α) (h:l.Nodup) : Function.Injective l.get := by
  induction l with
  | nil => intro i j e; exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons b l ih =>
    cases h with
    | cons hn hl =>
      intro i j e
      obtain ⟨i,hi⟩:=i; obtain ⟨j,hj⟩:=j
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          have he : b=l.get ⟨j,Nat.lt_of_succ_lt_succ hj⟩ := e
          exact False.elim (hn _ (getOrigin l _) he)
      | succ i =>
        cases j with
        | zero =>
          have he : l.get ⟨i,Nat.lt_of_succ_lt_succ hi⟩=b := e
          exact False.elim (hn _ (getOrigin l _) he.symm)
        | succ j =>
          have hq : (⟨i,Nat.lt_of_succ_lt_succ hi⟩:Fin l.length)=⟨j,Nat.lt_of_succ_lt_succ hj⟩ := ih hl e
          exact Fin.eq_of_val_eq (congrArg Nat.succ (congrArg Fin.val hq))
theorem injectiveNodup {α:Type u} (l:List α) (h:Function.Injective l.get) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons b l ih =>
    apply List.Pairwise.cons
    · intro a ha e
      have hb:b∈l:=e.symm ▸ ha
      obtain ⟨i,he⟩:=memIndex l b hb
      have eq : (⟨0,Nat.succ_pos l.length⟩:Fin (b::l).length)=⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ := h he.symm
      exact Nat.noConfusion (congrArg Fin.val eq)
    · apply ih
      intro i j e
      have eq : (⟨i.val+1,Nat.succ_lt_succ i.isLt⟩:Fin (b::l).length)=⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ := h e
      exact Fin.eq_of_val_eq (Nat.succ.inj (congrArg Fin.val eq))
theorem getBijective (c:Peanlib.ListBoolCount.Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) :
    Function.Bijective l.get ↔ ∀ a,l.count a=1 := by
  constructor
  · intro h a
    obtain ⟨i,hi⟩:=h.2 a
    exact oneOfMem c l a (injectiveNodup l h.1) (hi ▸ getOrigin l i)
  · intro h
    constructor
    · exact nodupInjective l ((nodupOne c l).mpr (fun a _=>h a))
    · intro a
      cases memOrNot a l with
      | inl hm => exact memIndex l a hm
      | inr hm => exact False.elim (Nat.noConfusion ((h a).symm.trans ((countZero c a l).mpr hm)))
end Peanlib.ListNodupCount
#print axioms Peanlib.ListNodupCount.getOrigin
#print axioms Peanlib.ListNodupCount.memIndex
#print axioms Peanlib.ListNodupCount.nodupInjective
#print axioms Peanlib.ListNodupCount.injectiveNodup
#print axioms Peanlib.ListNodupCount.getBijective

