import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinOptionFind
theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)
abbrev State (α : Sort u) := PSigma (fun _ : α => Nat)
def measure (n : Nat) (z : State α) : Nat := match z with | ⟨_,i⟩ => n-i
theorem decrease {i n : Nat} (h : i<n) : n-(i+1)<n-i := by
  rw [Nat.sub_succ]
  obtain ⟨k,e⟩ := Nat.le.dest h
  have ep : i+k.succ=n := (Nat.add_succ i k).trans ((Nat.succ_add i k).symm.trans e)
  have he : n-i=k.succ := (congrArg (fun z => z-i) ep.symm).trans (undo i k.succ)
  exact Nat.sub_lt (Eq.mpr (congrArg (fun z => 0<z) he) (Nat.succ_pos k)) (Nat.succ_pos 0)
def body (n : Nat) (f : α → Fin n → α) (z : State α)
    (rec : (y : State α) → measure n y<measure n z → α) : α :=
  match z with
  | ⟨x,i⟩ =>
    if h : i<n then rec ⟨f x ⟨i,h⟩,i+1⟩ (decrease h) else x
@[inline] def foldl (n : Nat) (f : α → Fin n → α) (init : α) : α :=
  WellFounded.Nat.fix (measure n) (body n f) ⟨init,0⟩
def find {n:Nat} (p:Fin n→Bool) : Option (Fin n) :=
  foldl n (fun r i => r <|> Option.guard p i) none
def step {n : Nat} (p : Fin n → Bool) (r : Option (Fin n)) (i : Fin n) := r <|> Option.guard p i
def Good {n : Nat} (p : Fin n → Bool) (i : Nat) (r : Option (Fin n)) : Prop :=
  match r with
  | none => ∀ j : Fin n, j.val<i → ¬p j=true
  | some k => k.val<i ∧ p k=true ∧ ∀ j : Fin n, j<k → ¬p j=true
def Final {n : Nat} (p : Fin n → Bool) (r : Option (Fin n)) : Prop :=
  match r with
  | none => ∀ j : Fin n, ¬p j=true
  | some k => p k=true ∧ ∀ j : Fin n, j<k → ¬p j=true
theorem goodStep {n : Nat} (p : Fin n → Bool) (i : Nat) (hi : i<n) (r : Option (Fin n))
    (h : Good p i r) : Good p (i+1) (step p r ⟨i,hi⟩) := by
  cases r with
  | some k =>
    exact ⟨Nat.lt_trans h.1 (Nat.lt_succ_self _),h.2⟩
  | none =>
    unfold step Option.guard
    change Good p (i+1) (if p ⟨i,hi⟩=true then some ⟨i,hi⟩ else none)
    by_cases he : p ⟨i,hi⟩=true
    · rw [if_pos he]
      exact ⟨Nat.lt_succ_self i,he,fun j hj => h j hj⟩
    · rw [if_neg he]
      intro j hj hp
      have hjle := Nat.le_of_lt_succ hj
      by_cases eq : j.val=i
      · exact he (Eq.mp (congrArg (fun z => p z=true) (Fin.ext eq)) hp)
      · exact h j (Nat.lt_of_le_of_ne hjle eq) hp
theorem goodFinish {n : Nat} (p : Fin n → Bool) (i : Nat) (hi : n≤i) (r : Option (Fin n))
    (h : Good p i r) : Final p r := by
  cases r with
  | none => exact fun j => h j (Nat.lt_of_lt_of_le j.isLt hi)
  | some k => exact h.2
theorem goGood {n : Nat} (p : Fin n → Bool) (fuel i : Nat) (r : Option (Fin n)) (hf : measure n (⟨r,i⟩ : State (Option (Fin n)))<fuel)
    (h : Good p i r) :
    Final p (WellFounded.Nat.fix.go (measure n) (body n (step p)) fuel ⟨r,i⟩ hf) := by
  induction fuel generalizing i r with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ fuel ih =>
    change Final p (body n (step p) ⟨r,i⟩ (fun y hy => WellFounded.Nat.fix.go (measure n) (body n (step p)) fuel y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_add_one hf))))
    change Final p (if hh : i<n then WellFounded.Nat.fix.go (measure n) (body n (step p)) fuel ⟨step p r ⟨i,hh⟩,i+1⟩ (Nat.lt_of_lt_of_le (decrease hh) (Nat.le_of_lt_add_one hf)) else r)
    by_cases hi : i<n
    · rw [dif_pos hi]
      exact ih (i+1) (step p r ⟨i,hi⟩) _ (goodStep p i hi r h)
    · rw [dif_neg hi]
      exact goodFinish p i (Nat.le_of_not_gt hi) r h
theorem correct {n : Nat} (p : Fin n → Bool) : Final p (find p) := by
  unfold find foldl WellFounded.Nat.fix
  exact goGood p _ _ none _ (fun j hj => False.elim (Nat.not_lt_zero _ hj))
end Peanlib.FinOptionFind
#print axioms WellFounded.Nat.fix
#print axioms Peanlib.FinOptionFind.foldl
#print axioms Peanlib.FinOptionFind.goodStep
#print axioms Peanlib.FinOptionFind.goodFinish
#print axioms Peanlib.FinOptionFind.goGood
#print axioms Peanlib.FinOptionFind.correct
#print axioms Peanlib.FinOptionFind.find
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.find?) (mkConst `Peanlib.FinOptionFind.find) | throwError "kernel rejected Fin.find?"
  IO.println "kernel Fin.find? definitional identity"
