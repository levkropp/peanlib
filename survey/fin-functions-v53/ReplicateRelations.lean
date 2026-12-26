import ReplicateExact
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Sort
namespace Peanlib.ReplicateRelations
open Peanlib.NatRangeExact Peanlib.ReplicateExact

theorem pairwiseRep (c:RangeCert) {α:Type u} (R:α→α→Prop) (a:α) (n:Nat) (h:R a a) : (List.replicate n a).Pairwise R := by
  induction n with
  | zero=>exact List.Pairwise.nil
  | succ n ih=>
    apply List.Pairwise.cons
    · intro b hb;have e:=eqMem c a b n hb;exact e.symm ▸ h
    · exact ih

theorem pairwiseRefl (c:RangeCert) {α:Type u} (R:α→α→Prop) (a:α) (n:Nat) [Std.Refl R] : (List.replicate n a).Pairwise R := pairwiseRep c R a n (Std.Refl.refl a)

theorem pairwiseChain {α:Type u} {R:α→α→Prop} {l:List α} (h:l.Pairwise R) : l.IsChain R := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>
    cases l with
    | nil=>exact .singleton _
    | cons b l=>cases h with | cons ha hb=>exact .cons_cons (ha b (.head _)) (ih hb)

theorem chainRep (c:RangeCert) {α:Type u} (R:α→α→Prop) (n:Nat) (a:α) (h:R a a) : (List.replicate n a).IsChain R := pairwiseChain (pairwiseRep c R a n h)

theorem chainHead {α:Type u} (a:α) (l:List α) (h:(a::l).IsChain Eq) : ∀ b∈l,b=a := by
  induction l generalizing a with
  | nil=>intro b hb;exact False.elim (nomatch hb)
  | cons b l ih=>
    cases h with
    | cons_cons e hl=>
      intro x hx
      cases hx with
      | head=>exact e.symm
      | tail _ hx=>exact (ih b hl x hx).trans e.symm

theorem chainCons (c:RangeCert) {α:Type u} (a:α) (l:List α) : (a::l).IsChain Eq↔l=List.replicate l.length a := by
  constructor
  · intro h;exact allReplicate a l (chainHead a l h)
  · intro e
    have h := chainRep c Eq (l.length+1) a rfl
    change (a::List.replicate l.length a).IsChain Eq at h
    exact Eq.mpr (congrArg (fun t=>(a::t).IsChain Eq) e) h

theorem headMem {α:Type u} (a b:α) (l:List α) (h:b∈(a::l).head?) : b=a := by
  change b∈some a at h
  cases h
  rfl

theorem chainEq (c:RangeCert) {α:Type u} (l:List α) : l.IsChain Eq↔∀ a∈l.head?,l=List.replicate l.length a := by
  cases l with
  | nil=>exact ⟨fun _ a h=>rfl,fun _=>.nil⟩
  | cons b l=>
    constructor
    · intro h a ha
      have e:=headMem b a l ha
      subst a
      exact congrArg (List.cons b) ((chainCons c b l).mp h)
    · intro h
      have e:=h b rfl
      change b::l=b::List.replicate l.length b at e
      exact (chainCons c b l).mpr (List.cons.inj e).2

theorem getMem {α:Type u} (l:List α) (i:Fin l.length) : l.get i∈l := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih=>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero=>exact .head _
    | succ i=>exact .tail _ (ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩)

theorem getLastMem {α:Type u} (l:List α) (h:l≠[]) : l.getLast h∈l := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>exact .head _
    | cons b l=>exact .tail _ (ih (fun e=>nomatch e))

theorem sortedRep (c:RangeCert) {α:Type u} [Preorder α] (a:α) (n:Nat) : ∀ ⦃i j:Fin (List.replicate n a).length⦄,i.val≤j.val→(List.replicate n a).get i≤(List.replicate n a).get j := by
  intro i j hij
  have hi:=eqMem c a _ n (getMem _ i)
  have hj:=eqMem c a _ n (getMem _ j)
  exact Eq.mpr (congrArg₂ (fun x y:α=>x≤y) hi hj) (Preorder.le_refl a)

theorem lastRep (c:RangeCert) {α:Type u} (n:Nat) (a:α) (h:List.replicate (n+1) a≠[]) : (List.replicate (n+1) a).getLast h=a :=
  eqMem c a _ (n+1) (getLastMem _ h)
end Peanlib.ReplicateRelations
#print axioms Peanlib.ReplicateRelations.pairwiseRep
#print axioms Peanlib.ReplicateRelations.pairwiseRefl
#print axioms Peanlib.ReplicateRelations.pairwiseChain
#print axioms Peanlib.ReplicateRelations.chainRep
#print axioms Peanlib.ReplicateRelations.chainHead
#print axioms Peanlib.ReplicateRelations.chainCons
#print axioms Peanlib.ReplicateRelations.headMem
#print axioms Peanlib.ReplicateRelations.chainEq
#print axioms Peanlib.ReplicateRelations.getMem
#print axioms Peanlib.ReplicateRelations.getLastMem
#print axioms Peanlib.ReplicateRelations.sortedRep
#print axioms Peanlib.ReplicateRelations.lastRep