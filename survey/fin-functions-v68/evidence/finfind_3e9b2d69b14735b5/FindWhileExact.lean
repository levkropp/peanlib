import TakeWhileExact
namespace Peanlib.FindWhileExact
open Peanlib.ListFirstShape Peanlib.TakeWhileExact
open Peanlib.ListBoolCount hiding Cert
abbrev Cert := Peanlib.FinPredicate.Cert

theorem priorFalse {α:Type u} (p:α→Bool) (a:α) (h:bit p a≠1) : p a=false := bitNotOne p a h

theorem firstHit {α:Type u} (p:α→Bool) (l:List α) (k:Nat) (hk:k<l.length)
    (h:readBool p l k=1) (before:∀ j<k,readBool p l j≠1) :
    l.find? p=(l.dropWhile (fun a=>!p a)).head? ∧ (l.dropWhile (fun a=>!p a))≠[] := by
  induction l generalizing k with
  | nil=>exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l ih=>
    cases k with
    | zero=>
      have hp:=bitOne p a h
      change (bif p a then some a else l.find? p)=(List.dropWhile (fun a=>!p a) (a::l)).head? ∧ _
      rw [List.dropWhile,hp]
      refine ⟨rfl,?_⟩;intro e;cases e
    | succ k=>
      have hp:=bitNotOne p a (before 0 (Nat.succ_pos k))
      have res:=ih k (Nat.lt_of_succ_lt_succ hk) h (fun j hj=>before (j+1) (Nat.succ_lt_succ hj))
      change (bif p a then some a else l.find? p)=(List.dropWhile (fun a=>!p a) (a::l)).head? ∧ _
      rw [List.dropWhile,hp]
      exact res

theorem findNone {α:Type u} (p:α→Bool) (l:List α) (h:∀ a∈l,p a=false) : l.find? p=none := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change (bif p a then some a else l.find? p)=none;rw [h a (.head _)];exact ih (fun x hx=>h x (.tail _ hx))

theorem findHead (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : l.find? p=(l.dropWhile (fun a=>!p a)).head? := by
  cases allOrMiss (fun a=>!p a) l with
  | inl all=>
    have h:∀ a∈l,p a=false:=by intro a ha;have e:=all a ha;cases z:p a with | false=>rfl | true=>exact False.elim (Bool.noConfusion (z ▸ e))
    rw [findNone p l h,(dropNil c (fun a=>!p a) l).mpr all];rfl
  | inr fail=>
    obtain ⟨a,ha,hp⟩:=fail
    have e:p a=true:=by cases z:p a with | true=>rfl | false=>exact False.elim (Bool.noConfusion (z ▸ hp))
    -- Equality of arbitrary elements need not be decidable; use structural induction
    -- accompanied by the certified first-hit theorem for Boolean search shape.
    induction l with
    | nil=>rfl
    | cons b l ih=>
      cases h:p b with
      | true=>
        change (bif p b then some b else l.find? p)=(List.dropWhile (fun a=>!p a) (b::l)).head?
        rw [List.dropWhile,h]
        rfl
      | false=>
        change (bif p b then some b else l.find? p)=(List.dropWhile (fun a=>!p a) (b::l)).head?
        rw [List.dropWhile,h]
        cases ha with
        | head=>exact False.elim (Bool.noConfusion (h.symm.trans e))
        | tail _ ha=>exact ih ha

theorem findNotHead (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : l.find? (fun a=>!p a)=(l.dropWhile p).head? := by
  have e:=findHead c (fun a=>!p a) l
  have dropEq : l.dropWhile (fun a=>!(!p a))=l.dropWhile p := by
    induction l with
    | nil=>rfl
    | cons a l ih=>rw [List.dropWhile,List.dropWhile];cases h:p a with | false=>rfl | true=>exact ih (findHead c (fun a=>!p a) l)
  exact e.trans (congrArg List.head? dropEq)

theorem nonemptyFound (c:Cert) {α:Type u} (p:α→Bool) (l:List α) (h:∃ a∈l,p a) : l.dropWhile (fun a=>!p a)≠[] := by
  intro e
  obtain ⟨a,ha,hp⟩:=h
  exact Bool.noConfusion (hp ▸ (dropNil c (fun a=>!p a) l).mp e a ha)

theorem nonemptyNotFound (c:Cert) {α:Type u} (p:α→Bool) (l:List α) (h:∃ a∈l,¬p a) : l.dropWhile p≠[] := by
  intro e
  obtain ⟨a,ha,hp⟩:=h
  exact hp ((dropNil c p l).mp e a ha)

theorem headOption {α:Type u} (l:List α) (h:l≠[]) : l.head?=some (l.head h) := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl

theorem findHeadSome (c:Cert) {α:Type u} (p:α→Bool) (l:List α) (h:∃ a∈l,p a) : l.find? p=some ((l.dropWhile (fun a=>!p a)).head (nonemptyFound c p l h)) :=
  (findHead c p l).trans (headOption _ _)

theorem findNotHeadSome (c:Cert) {α:Type u} (p:α→Bool) (l:List α) (h:∃ a∈l,¬p a) : l.find? (fun a=>!p a)=some ((l.dropWhile p).head (nonemptyNotFound c p l h)) :=
  (findNotHead c p l).trans (headOption _ _)

#print axioms nonemptyFound
#print axioms nonemptyNotFound
#print axioms headOption
#print axioms findHeadSome
#print axioms findNotHeadSome
#print axioms firstHit
#print axioms findNone
#print axioms findHead
#print axioms findNotHead
end Peanlib.FindWhileExact
