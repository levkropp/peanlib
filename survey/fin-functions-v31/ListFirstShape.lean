import ListBoolCount
import FinPredicateSupport
import Mathlib.Data.List.TakeWhile
namespace Peanlib.ListFirstShape
open Peanlib.ListBoolCount hiding Cert
open Peanlib.FinTableBase
abbrev Cert := Peanlib.FinPredicate.Cert
theorem firstMarked {α:Type u} (cert:Cert) (p:α→Bool) (l:List α) (h:∃ a∈l,p a=true)
    (no:∀ k, k<l.length → readBool p l k=1 → (∀ j<k,readBool p l j≠1) → False) : False := by
  obtain ⟨a,ha,hp⟩ := h
  obtain ⟨i,hi,e⟩ := originRead p l a ha
  apply tableExists (Peanlib.FinPredicate.append cert) (readBool p l) l.length
  intro a ha
  apply ha
  intro b t
  have ex : NEx (fun i=>NPair (NLt i l.length) (Cell a b i 1)) :=
    fun no=>no i (fun k=>k ((nLtIff _ _).mpr hi) (Eq.mp (congrArg (Cell a b i) (e.trans (if_pos hp))) (t i ((nLtIff _ _).mpr hi))))
  apply Peanlib.FinPredicate.minimum cert a b l.length ex
  intro k hk
  apply hk
  intro hkn rest
  apply rest
  intro hmark hprior
  have hk' := (nLtIff _ _).mp hkn
  have eh := cellUnique (t k hkn) hmark
  exact no k hk' eh (fun j hj he=>hprior j ((nLtIff _ _).mpr hj) (Eq.mp (congrArg (Cell a b j) he) (t j ((nLtIff _ _).mpr (Nat.lt_trans hj hk')))))
theorem bitOne {α:Type u} (p:α→Bool) (a:α) (h:bit p a=1) : p a=true := by
  cases hp:p a
  · exact False.elim (Nat.noConfusion ((if_neg (fun ht=>Bool.noConfusion (hp.symm.trans ht))).symm.trans h))
  · rfl
theorem bitNotOne {α:Type u} (p:α→Bool) (a:α) (h:bit p a≠1) : p a=false := by
  cases hp:p a
  · rfl
  · exact False.elim (h (if_pos hp))
theorem eraseMinLen {α:Type u} (p:α→Bool) (l:List α) (k:Nat) (hk:k<l.length) (h:readBool p l k=1) (before:∀ j<k,readBool p l j≠1) :
    (l.eraseP p).length+1=l.length := by
  induction l generalizing k with
  | nil => exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l ih =>
    cases k with
    | zero =>
      have hp := bitOne p a h
      change (bif p a then l else a::l.eraseP p).length+1=_
      rw [hp]
      rfl
    | succ k =>
      have h0 : bit p a≠1 := before 0 (Nat.succ_pos k)
      have hp := bitNotOne p a h0
      have e := ih k (Nat.lt_of_succ_lt_succ hk) h (fun j hj=>before (j+1) (Nat.succ_lt_succ hj))
      change (bif p a then l else a::l.eraseP p).length+1=_
      rw [hp]
      exact congrArg Nat.succ e
theorem eraseLen (cert:Cert) {α:Type u} (p:α→Bool) (l:List α) (a:α) (ha:a∈l) (hp:p a) :
    (l.eraseP p).length+1=l.length := by
  apply Decidable.byContradiction
  intro no
  exact firstMarked cert p l ⟨a,ha,hp⟩ (fun k hk h before=>no (eraseMinLen p l k hk h before))
theorem eraseAsPredicate {α:Type u} [BEq α] (l:List α) (a:α) : l.erase a=l.eraseP (fun b=>b==a) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change (match b==a with | true=>l | false=>b::l.erase a)=(bif b==a then l else b::l.eraseP (fun c=>c==a))
    cases h:b==a
    · exact congrArg (List.cons b) ih
    · rfl
theorem eraseElemLen (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (ha:a∈l) :
    (l.erase a).length+1=l.length := by
  rw [eraseAsPredicate l a]
  exact eraseLen cert (fun b=>b==a) l a ha (beq_self_eq_true a)
theorem dropAll {α:Type u} (p:α→Bool) (l:List α) (h:∀ a∈l,p a=true) : (l.dropWhile p).length=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (match p a with | true=>l.dropWhile p | false=>a::l).length=_
    rw [h a (.head _)]
    exact ih (fun x hx=>h x (.tail a hx))
theorem firstFalseDropBound {α:Type u} (p:α→Bool) (l:List α) (k:Nat) (hk:k<l.length)
    (h:readBool (fun a=>!p a) l k=1) (before:∀ j<k,readBool (fun a=>!p a) l j≠1) :
    (l.dropWhile p).length≤l.length := by
  induction l generalizing k with
  | nil => exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l ih =>
    cases k with
    | zero =>
      have e := bitOne (fun a=>!p a) a h
      have hp:p a=false := by cases h:p a; rfl; exact False.elim (Bool.noConfusion (h ▸ e))
      change (match p a with | true=>l.dropWhile p | false=>a::l).length≤_
      rw [hp]
    | succ k =>
      have e := bitNotOne (fun a=>!p a) a (before 0 (Nat.succ_pos k))
      have hp:p a=true := by cases h:p a; exact False.elim (Bool.noConfusion (h ▸ e)); rfl
      change (match p a with | true=>l.dropWhile p | false=>a::l).length≤_
      rw [hp]
      exact Nat.le_trans (ih k (Nat.lt_of_succ_lt_succ hk) h (fun j hj=>before (j+1) (Nat.succ_lt_succ hj))) (Nat.le_succ _)
theorem dropWhileBound (cert:Cert) {α:Type u} (p:α→Bool) (l:List α) : (l.dropWhile p).length≤l.length := by
  cases allOrMiss p l with
  | inl h => exact Eq.mpr (congrArg (fun z=>z≤l.length) (dropAll p l h)) (Nat.zero_le _)
  | inr h =>
    obtain ⟨a,ha,hp⟩ := h
    have he : (!p a)=true := hp ▸ rfl
    apply Decidable.byContradiction
    intro no
    exact firstMarked cert (fun a=>!p a) l ⟨a,ha,he⟩ (fun k hk hit prior=>no (firstFalseDropBound p l k hk hit prior))
end Peanlib.ListFirstShape
#print axioms Peanlib.ListFirstShape.firstMarked
#print axioms Peanlib.ListFirstShape.bitOne
#print axioms Peanlib.ListFirstShape.bitNotOne
#print axioms Peanlib.ListFirstShape.eraseMinLen
#print axioms Peanlib.ListFirstShape.eraseLen
#print axioms Peanlib.ListFirstShape.eraseAsPredicate
#print axioms Peanlib.ListFirstShape.eraseElemLen
#print axioms Peanlib.ListFirstShape.dropAll
#print axioms Peanlib.ListFirstShape.firstFalseDropBound
#print axioms Peanlib.ListFirstShape.dropWhileBound
