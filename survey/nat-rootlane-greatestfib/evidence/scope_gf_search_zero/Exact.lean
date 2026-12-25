import GraphBridge
import Mathlib.Data.Nat.Fib.Zeckendorf
namespace Peanlib.GreatestFibView
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def cleanFindGreatest (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | Nat.succ k => if P (Nat.succ k) then Nat.succ k else cleanFindGreatest P k

def cleanGreatestFib (n : Nat) : Nat := cleanFindGreatest (fun k=>fibNat k≤n) (n+1)

theorem boundedSearch (P : Nat→Prop) [DecidablePred P] (h0 : P 0) (k : Nat) :
    P (cleanFindGreatest P k) ∧ cleanFindGreatest P k≤k ∧ (∀ j, j≤k → P j → j≤cleanFindGreatest P k) := by
  induction k with
  | zero => exact ⟨h0,Nat.le_refl _,fun j hj _=>hj⟩
  | succ k ih =>
    let q := if P k.succ then k.succ else cleanFindGreatest P k
    change P q ∧ q≤k.succ ∧ (∀ j, j≤k.succ → P j → j≤q)
    by_cases H : P k.succ
    · change P (if P k.succ then k.succ else cleanFindGreatest P k) ∧ _
      unfold q
      rw [if_pos H]
      exact ⟨H,Nat.le_refl _,fun j hj _=>hj⟩
    · unfold q
      rw [if_neg H]
      refine ⟨ih.1,Nat.le_trans ih.2.1 (Nat.le_succ _),?_⟩
      intro j hj hjp
      have ne : j≠k.succ := fun e=>H (e ▸ hjp)
      exact ih.2.2 j (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj ne)) hjp

def SearchPA (n g : Nat) : Prop :=
  nPair (nle g n.succ) (nPair (∀ a, nFib g a → nle a n)
    (∀ j a : Nat, nFib j a → nle j n.succ → nle a n → nle j g))

theorem searchGraph (fibTotal : ∀ n, nEx (nFib n)) (n : Nat) : SearchPA n (cleanGreatestFib n) := by
  let g := cleanGreatestFib n
  have spec := boundedSearch (fun k=>fibNat k≤n) (Nat.zero_le n) (n+1)
  change fibNat g≤n ∧ g≤n.succ ∧ (∀ j, j≤n.succ→fibNat j≤n→j≤g) at spec
  unfold SearchPA
  intro no; apply no ((nleIff _ _).mpr spec.2.1)
  intro no; apply no
  · intro a ha
    have E := (nFibIff fibTotal g a).mp ha
    exact (nleIff _ _).mpr (E.symm ▸ spec.1)
  · intro j a ha hj hval
    have E := (nFibIff fibTotal j a).mp ha
    have hb : fibNat j≤n := E ▸ (nleIff _ _).mp hval
    exact (nleIff _ _).mpr (spec.2.2 j ((nleIff _ _).mp hj) hb)
end Peanlib.GreatestFibView

namespace Peanlib.GreatestFibExact
open Peanlib.GreatestFibView Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactZero : ∀ {n : Nat}, (Peanlib.GreatestFibView.cleanGreatestFib n)=0 ↔ n=0 := by
  intro n
  have cert := Replay.exportedNegative n (cleanGreatestFib n) (searchGraph Peanlib.Checked.fib_total.exportedNegative n)
  constructor
  · intro H
    exact Decidable.byContradiction (fun no=>cert (fun fwd rev=>no (fwd H)))
  · intro H
    exact Decidable.byContradiction (fun no=>cert (fun fwd rev=>no (rev H)))

theorem exactNeZero : ∀ {n : Nat}, (Peanlib.GreatestFibView.cleanGreatestFib n)≠0 ↔ n≠0 := by
  intro n
  constructor
  · intro H e; exact H (exactZero.mpr e)
  · intro H e; exact H (exactZero.mp e)

theorem exactPos : ∀ {n : Nat}, 0<(Peanlib.GreatestFibView.cleanGreatestFib n) ↔ 0<n := by
  intro n
  constructor
  · intro H; exact Nat.pos_of_ne_zero (fun e=>Nat.ne_of_gt H (exactZero.mpr e))
  · intro H; exact Nat.pos_of_ne_zero (fun e=>Nat.ne_of_gt H (exactZero.mp e))
end Peanlib.GreatestFibExact
#print axioms Peanlib.GreatestFibExact.exactZero
#print axioms Peanlib.GreatestFibExact.exactNeZero
#print axioms Peanlib.GreatestFibExact.exactPos
