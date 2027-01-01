import Mathlib.Data.Finite.Set
import Lean.Util.CollectAxioms
namespace RatFiniteFilter
def zeroCF (n : Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
@[elab_as_elim] def finCasesCF {n : Nat} {motive : Fin (n+1) → Sort u}
    (zero : motive (zeroCF n)) (succ : ∀ i : Fin n, motive i.succ) : ∀ i : Fin (n+1), motive i :=
  fun i => Fin.rec (motive := motive)
    (fun v h => Nat.casesOn (motive := fun w => ∀ h : w<n+1, motive ⟨w,h⟩) v
       (fun _ => zero) (fun k h => succ ⟨k,Nat.lt_of_succ_lt_succ h⟩) h) i
def tail {n : Nat} {P : Fin (n+1) → Prop} (x : {i : Fin n // P i.succ}) : {i : Fin (n+1) // P i} :=
  ⟨x.val.succ, x.property⟩

def keepF {n k : Nat} {P : Fin (n+1) → Prop}
    (e : {i : Fin n // P i.succ} ≃ Fin k) (x : {i : Fin (n+1) // P i}) : Fin (k+1) :=
  finCasesCF (motive := fun i => P i → Fin (k+1))
    (fun _ => zeroCF k) (fun i h => (e.toFun ⟨i,h⟩).succ) x.val x.property
def keepG {n k : Nat} {P : Fin (n+1) → Prop}
    (e : {i : Fin n // P i.succ} ≃ Fin k) (h0 : P (zeroCF n)) (j : Fin (k+1)) : {i : Fin (n+1) // P i} :=
  finCasesCF (motive := fun _ => {i : Fin (n+1) // P i})
    ⟨zeroCF n,h0⟩ (fun j => tail (e.invFun j)) j

theorem keepLeft {n k : Nat} {P : Fin (n+1) → Prop}
    (e : {i : Fin n // P i.succ} ≃ Fin k) (h0 : P (zeroCF n)) :
    ∀ (i : Fin (n+1)) (h : P i), keepG e h0 (keepF e ⟨i,h⟩) = ⟨i,h⟩ := by
  apply finCasesCF
  · intro h
    rfl
  · intro i h
    change tail (e.invFun (e.toFun ⟨i,h⟩)) = ⟨i.succ,h⟩
    exact congrArg tail (e.left_inv ⟨i,h⟩)
theorem keepRight {n k : Nat} {P : Fin (n+1) → Prop}
    (e : {i : Fin n // P i.succ} ≃ Fin k) (h0 : P (zeroCF n)) :
    ∀ j : Fin (k+1), keepF e (keepG e h0 j) = j := by
  apply finCasesCF
  · rfl
  · intro j
    change (e.toFun (e.invFun j)).succ = j.succ
    exact congrArg Fin.succ (e.right_inv j)

def keepEquiv {n k : Nat} {P : Fin (n+1) → Prop}
    (e : {i : Fin n // P i.succ} ≃ Fin k) (h0 : P (zeroCF n)) :
    {i : Fin (n+1) // P i} ≃ Fin (k+1) :=
  ⟨keepF e, keepG e h0, fun x => keepLeft e h0 x.val x.property, keepRight e h0⟩

def skipF {n k : Nat} {P : Fin (n+1) → Prop}
    (e : {i : Fin n // P i.succ} ≃ Fin k) (h0 : ¬ P (zeroCF n)) (x : {i : Fin (n+1) // P i}) : Fin k :=
  finCasesCF (motive := fun i => P i → Fin k)
    (fun h => False.elim (h0 h)) (fun i h => e.toFun ⟨i,h⟩) x.val x.property
def skipG {n k : Nat} {P : Fin (n+1) → Prop}
    (e : {i : Fin n // P i.succ} ≃ Fin k) (j : Fin k) : {i : Fin (n+1) // P i} :=
  tail (e.invFun j)

theorem skipLeft {n k : Nat} {P : Fin (n+1) → Prop}
    (e : {i : Fin n // P i.succ} ≃ Fin k) (h0 : ¬ P (zeroCF n)) :
    ∀ (i : Fin (n+1)) (h : P i), skipG e (skipF e h0 ⟨i,h⟩) = ⟨i,h⟩ := by
  apply finCasesCF
  · intro h
    exact False.elim (h0 h)
  · intro i h
    change tail (e.invFun (e.toFun ⟨i,h⟩)) = ⟨i.succ,h⟩
    exact congrArg tail (e.left_inv ⟨i,h⟩)
theorem skipRight {n k : Nat} {P : Fin (n+1) → Prop}
    (e : {i : Fin n // P i.succ} ≃ Fin k) (h0 : ¬ P (zeroCF n)) :
    ∀ j : Fin k, skipF e h0 (skipG e j) = j := by
  intro j
  change e.toFun (e.invFun j) = j
  exact e.right_inv j

def skipEquiv {n k : Nat} {P : Fin (n+1) → Prop}
    (e : {i : Fin n // P i.succ} ≃ Fin k) (h0 : ¬ P (zeroCF n)) :
    {i : Fin (n+1) // P i} ≃ Fin k :=
  ⟨skipF e h0, skipG e, fun x => skipLeft e h0 x.val x.property, skipRight e h0⟩

theorem finiteFilter (n : Nat) (P : Fin n → Prop) (dec : ∀ i, Decidable (P i)) :
    Finite {i : Fin n // P i} := by
  induction n with
  | zero =>
    exact Finite.intro ⟨fun x => x.val, Fin.elim0,
      fun x => Fin.elim0 x.val, fun j => Fin.elim0 j⟩
  | succ n ih =>
    have H := ih (fun i => P i.succ) (fun i => dec i.succ)
    cases H with
    | @intro k e =>
      cases dec (zeroCF n) with
      | isTrue h0 => exact Finite.intro (keepEquiv e h0)
      | isFalse h0 => exact Finite.intro (skipEquiv e h0)
#print axioms Fin.succ
#print axioms Fin.instOfNat
#print axioms Nat.lt_of_succ_lt_succ
#print axioms Fin.elim0
#print axioms Fin.rec
#print axioms finCasesCF
#print axioms keepF
#print axioms keepG
#print axioms keepLeft
#print axioms keepRight
#print axioms keepEquiv
#print axioms skipEquiv
#print axioms finiteFilter
end RatFiniteFilter

open Lean Elab Command in
run_cmd liftTermElabM do
  let ci ← getConstInfo `RatFiniteFilter.finCasesCF
  for c in (ci.value? (allowOpaque := true)).get!.getUsedConstants do
    let ax ← collectAxioms c
    unless ax.isEmpty do IO.println s!"{c}: {ax.toList}"

