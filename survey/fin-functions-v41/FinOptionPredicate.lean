import FinOptionFind
import FinPredicateSupport
import FinDecision
namespace Peanlib.FinOptionPredicate
set_option linter.style.haveILetI false
open Peanlib.FinOptionFind
open Peanlib.FinPredicate
theorem existsOfIsSome {n : Nat} (p : Fin n → Bool) (h : (find p).isSome) : ∃ i, p i=true := by
  have hc := correct p
  cases e : find p with
  | none => exact False.elim (Bool.noConfusion (Eq.mp (congrArg (fun r : Option (Fin n) => r.isSome=true) e) h))
  | some i =>
    have hh : Final p (some i) := Eq.mp (congrArg (Final p) e) hc
    exact ⟨i,hh.1⟩
theorem eqSomeOfExists (cert : Cert) {n : Nat} (p : Fin n → Bool) (h : ∃i,p i=true) :
    find p=some (FinFindClean.find (fun i=>p i=true) h) := by
  have hc := correct p
  cases e : find p with
  | none =>
    have hh : Final p none := Eq.mp (congrArg (Final p) e) hc
    obtain ⟨i,hi⟩ := h
    exact False.elim (hh i hi)
  | some i =>
    have hh : Final p (some i) := Eq.mp (congrArg (Final p) e) hc
    exact congrArg some ((eqIff cert (fun i=>p i=true) h i).mpr hh).symm
theorem someOfIsSome (cert : Cert) {n : Nat} (p : Fin n → Bool) (h : (find p).isSome) :
    find p=some (FinFindClean.find (fun i=>p i=true) (existsOfIsSome p h)) :=
  eqSomeOfExists cert p (existsOfIsSome p h)
theorem memIff (cert : Cert) {n : Nat} (p : Fin n → Bool) (i : Fin n) :
    i ∈ find p ↔ p i=true ∧ ∀ j : Fin n, j<i → ¬p j=true := by
  constructor
  · intro h
    exact Eq.mp (congrArg (Final p) (Option.mem_def.mp h)) (correct p)
  · intro h
    have he := eqSomeOfExists cert p ⟨i,h.1⟩
    exact Option.mem_def.mpr (he.trans (congrArg some ((eqIff cert (fun i=>p i=true) ⟨i,h.1⟩ i).mpr h)))
theorem isSomeOfEqTrue {n : Nat} (p : Fin n → Bool) (i : Fin n) (h : p i=true) : (find p).isSome := by
  have hc := correct p
  cases e : find p with
  | none => exact False.elim ((Eq.mp (congrArg (Final p) e) hc) i h)
  | some j => rfl
theorem getOfEqTrue (cert : Cert) {n : Nat} (p : Fin n → Bool) (i : Fin n) (h : p i=true) :
    (find p).get (isSomeOfEqTrue p i h)=FinFindClean.find (fun i=>p i=true) ⟨i,h⟩ :=
  Option.get_of_eq_some _ (eqSomeOfExists cert p ⟨i,h⟩)
theorem isSomeDecide {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃i,p i) :
    (find (fun i=>decide (p i))).isSome := by
  obtain ⟨i,hi⟩ := h
  exact isSomeOfEqTrue _ i (decide_eq_true hi)
theorem decideSome (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃i,p i) :
    find (fun i=>decide (p i))=some (FinFindClean.find p h) := by
  have hex : ∃i, decide (p i)=true := h.elim (fun i hi=>⟨i,decide_eq_true hi⟩)
  have hq := eqSomeOfExists cert (fun i=>decide (p i)) hex
  have hc := congrAll cert (fun i=>decide (p i)=true) p hex h (Iff.intro of_decide_eq_true decide_eq_true)
  exact hq.trans (congrArg some hc)
theorem memDecide (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃i,p i) :
    FinFindClean.find p h ∈ find (fun i=>decide (p i)) :=
  Option.mem_def.mpr (decideSome cert p h)
theorem getDecide (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃i,p i) :
    (find (fun i=>decide (p i))).get (isSomeDecide p h)=FinFindClean.find p h :=
  Option.get_of_eq_some _ (decideSome cert p h)
theorem eqDite (cert : Cert) {n : Nat} (p : Fin n → Bool) :
    find p=@dite (Option (Fin n)) (∃i,p i=true) (FinDecision.existsFin (fun i=>p i=true))
      (fun h=>some (FinFindClean.find (fun i=>p i=true) h)) (fun _=>none) := by
  letI := FinDecision.existsFin (fun i=>p i=true)
  by_cases h : ∃i,p i=true
  · rw [dif_pos h]
    exact eqSomeOfExists cert p h
  · rw [dif_neg h]
    have hc := correct p
    cases e : find p with
    | none => rfl
    | some i => exact False.elim (h ⟨i,(Eq.mp (congrArg (Final p) e) hc).1⟩)
theorem decideDite (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    find (fun i=>decide (p i))=@dite (Option (Fin n)) (∃i,p i) (FinDecision.existsFin p)
      (fun h=>some (FinFindClean.find p h)) (fun _=>none) := by
  letI := FinDecision.existsFin p
  by_cases h : ∃i,p i
  · rw [dif_pos h]
    exact decideSome cert p h
  · rw [dif_neg h]
    have hc := correct (fun i=>decide (p i))
    cases e : find (fun i=>decide (p i)) with
    | none => rfl
    | some i => exact False.elim (h ⟨i,of_decide_eq_true ((Eq.mp (congrArg (Final (fun j=>decide (p j))) e) hc).1)⟩)
end Peanlib.FinOptionPredicate
#print axioms Peanlib.FinOptionPredicate.existsOfIsSome
#print axioms Peanlib.FinOptionPredicate.eqSomeOfExists
#print axioms Peanlib.FinOptionPredicate.someOfIsSome
#print axioms Peanlib.FinOptionPredicate.memIff
#print axioms Peanlib.FinOptionPredicate.isSomeOfEqTrue
#print axioms Peanlib.FinOptionPredicate.getOfEqTrue
#print axioms Peanlib.FinOptionPredicate.isSomeDecide
#print axioms Peanlib.FinOptionPredicate.decideSome
#print axioms Peanlib.FinOptionPredicate.memDecide
#print axioms Peanlib.FinOptionPredicate.getDecide

#print axioms Peanlib.FinOptionPredicate.eqDite
#print axioms Peanlib.FinOptionPredicate.decideDite
