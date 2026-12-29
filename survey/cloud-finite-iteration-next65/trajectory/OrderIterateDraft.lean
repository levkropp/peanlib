-- Source-only; finite index propagation is the published actual PA root,
-- via the previously checked ArchDraft import. No source proof reuse.
import ArchDraft
import Mathlib.Order.Iterate
namespace Peanlib.CloudOrderIterate
open Function Peanlib.SuccPredArchDraft
universe u v
set_option maxHeartbeats 0

private theorem path (P : Nat → Prop) (z : P 0) (s : ∀ k,P k → P (k+1))
    (n : Nat) : P n :=
  Peanlib.CloudNatCastMapPrime.propagate P z s n

private theorem itStep {α : Type u} (f : α → α) (n : Nat) (x : α) :
    f^[n.succ] x = f (f^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

section Sequences
variable {α : Type u} [Preorder α] {f : α → α} {x y : Nat → α}

theorem seqLE (hf : Monotone f) (n : Nat) (h0 : x 0 ≤ y 0)
    (hx : ∀ k < n, x (k+1) ≤ f (x k)) (hy : ∀ k < n, f (y k) ≤ y (k+1)) :
    x n ≤ y n := by
  refine path (fun k => k ≤ n → x k ≤ y k) (fun _ => h0) ?_ n (Nat.le_refl n)
  intro k ih hk
  have hkn : k < n := hk
  exact le_trans (hx k hkn) (le_trans (hf (ih (Nat.le_of_lt hkn))) (hy k hkn))

theorem seqPosLTLeft (hf : Monotone f) {n : Nat} (hn : 0 < n) (h0 : x 0 ≤ y 0)
    (hx : ∀ k < n, x (k+1) < f (x k)) (hy : ∀ k < n, f (y k) ≤ y (k+1)) :
    x n < y n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n =>
    have p := seqLE hf n h0
      (fun k hk => le_of_lt (hx k (Nat.lt_trans hk (Nat.lt_succ_self n))))
      (fun k hk => hy k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    exact lt_of_lt_of_le (hx n (Nat.lt_succ_self n))
      (le_trans (hf p) (hy n (Nat.lt_succ_self n)))

theorem seqPosLTRight (hf : Monotone f) {n : Nat} (hn : 0 < n) (h0 : x 0 ≤ y 0)
    (hx : ∀ k < n, x (k+1) ≤ f (x k)) (hy : ∀ k < n, f (y k) < y (k+1)) :
    x n < y n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n =>
    have p := seqLE hf n h0
      (fun k hk => hx k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      (fun k hk => le_of_lt (hy k (Nat.lt_trans hk (Nat.lt_succ_self n))))
    exact lt_of_le_of_lt (le_trans (hx n (Nat.lt_succ_self n)) (hf p))
      (hy n (Nat.lt_succ_self n))

theorem seqLTLeft (hf : Monotone f) (n : Nat) (h0 : x 0 < y 0)
    (hx : ∀ k < n, x (k+1) < f (x k)) (hy : ∀ k < n, f (y k) ≤ y (k+1)) :
    x n < y n := by
  cases n with
  | zero => exact h0
  | succ n => exact seqPosLTLeft hf (Nat.succ_pos _) (le_of_lt h0) hx hy

theorem seqLTRight (hf : Monotone f) (n : Nat) (h0 : x 0 < y 0)
    (hx : ∀ k < n, x (k+1) ≤ f (x k)) (hy : ∀ k < n, f (y k) < y (k+1)) :
    x n < y n := by
  cases n with
  | zero => exact h0
  | succ n => exact seqPosLTRight hf (Nat.succ_pos _) (le_of_lt h0) hx hy
end Sequences

section Maps
variable {α : Type u} [Preorder α] {f : α → α}
variable {β : Type v} {g : β → β} {h : β → α}

theorem compIterateLE (hf : Monotone f) (H : h ∘ g ≤ f ∘ h) (n : Nat) :
    h ∘ g^[n] ≤ f^[n] ∘ h := by
  intro x
  refine path (fun k => h (g^[k] x) ≤ f^[k] (h x)) le_rfl ?_ n
  intro k ih
  simp only [itStep]
  exact le_trans (H (g^[k] x)) (hf ih)

theorem iterateCompLE (hf : Monotone f) (H : f ∘ h ≤ h ∘ g) (n : Nat) :
    f^[n] ∘ h ≤ h ∘ g^[n] := by
  intro x
  refine path (fun k => f^[k] (h x) ≤ h (g^[k] x)) le_rfl ?_ n
  intro k ih
  simp only [itStep]
  exact le_trans (hf ih) (H (g^[k] x))

theorem iterateLEofLE {g : α → α} (hf : Monotone f) (h : f ≤ g) (n : Nat) :
    f^[n] ≤ g^[n] := by
  intro x
  refine path (fun k => f^[k] x ≤ g^[k] x) le_rfl ?_ n
  intro k ih
  simp only [itStep]
  exact le_trans (hf ih) (h _)

theorem leIterateofLE {g : α → α} (hg : Monotone g) (h : f ≤ g) (n : Nat) :
    f^[n] ≤ g^[n] := by
  intro x
  refine path (fun k => f^[k] x ≤ g^[k] x) le_rfl ?_ n
  intro k ih
  simp only [itStep]
  exact le_trans (h _) (hg ih)

theorem idLEIterate (h : id ≤ f) (n : Nat) : id ≤ f^[n] :=
  fun x => iterateLE f h x n

theorem iterateLEId (h : f ≤ id) (n : Nat) : f^[n] ≤ id :=
  fun x => iterateGE f h x n

theorem monoIterate (h : id ≤ f) : Monotone fun m => f^[m] :=
  fun _ _ hm x => iterateIntervalLE f h x hm

theorem antiIterate (h : f ≤ id) : Antitone fun m => f^[m] :=
  fun _ _ hm x => iterateIntervalGE f h x hm

private theorem mapLEIterate {a b : α} (hf : Monotone f) (h : a ≤ b) (n : Nat) :
    f^[n] a ≤ f^[n] b := by
  refine path (fun k => f^[k] a ≤ f^[k] b) h ?_ n
  intro k ih
  simp only [itStep]
  exact hf ih

private theorem mapLTIterate {a b : α} (hf : StrictMono f) (h : a < b) (n : Nat) :
    f^[n] a < f^[n] b := by
  refine path (fun k => f^[k] a < f^[k] b) h ?_ n
  intro k ih
  simp only [itStep]
  exact hf ih

theorem monoPoint {x : α} (hf : Monotone f) (hx : x ≤ f x) :
    Monotone fun n => f^[n] x := by
  intro m n h
  obtain ⟨d,e⟩ := Nat.le.dest h
  rw [←e]
  refine path (fun k => f^[m] x ≤ f^[m+k] x) le_rfl ?_ d
  intro k ih
  exact le_trans ih (mapLEIterate hf hx (m+k))

theorem antiPoint {x : α} (hf : Monotone f) (hx : f x ≤ x) :
    Antitone fun n => f^[n] x := by
  intro m n h
  obtain ⟨d,e⟩ := Nat.le.dest h
  rw [←e]
  refine path (fun k => f^[m+k] x ≤ f^[m] x) le_rfl ?_ d
  intro k ih
  exact le_trans (mapLEIterate hf hx (m+k)) ih

theorem strictPoint {x : α} (hf : StrictMono f) (hx : x < f x) :
    StrictMono fun n => f^[n] x := by
  intro m n h
  obtain ⟨d,e⟩ := Nat.le.dest (Nat.succ_le_of_lt h)
  rw [←e,Nat.succ_add]
  refine path (fun k => f^[m] x < f^[(m+k).succ] x) (mapLTIterate hf hx m) ?_ d
  intro k ih
  exact lt_trans ih (mapLTIterate hf hx ((m+k).succ))

theorem strictAntiPoint {x : α} (hf : StrictMono f) (hx : f x < x) :
    StrictAnti fun n => f^[n] x := by
  intro m n h
  obtain ⟨d,e⟩ := Nat.le.dest (Nat.succ_le_of_lt h)
  rw [←e,Nat.succ_add]
  refine path (fun k => f^[(m+k).succ] x < f^[m] x) (mapLTIterate hf hx m) ?_ d
  intro k ih
  exact lt_trans (mapLTIterate hf hx ((m+k).succ)) ih
end Maps

section Commuting
variable {α : Type u} [Preorder α] {f g : α → α}

private theorem commuteRight (h : Function.Commute f g) (n : Nat) (x : α) :
    f (g^[n] x) = g^[n] (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [itStep,itStep,h (g^[n] x),ih]

theorem commuteIterateLE (h : Function.Commute f g) (hf : Monotone f) (hg : Monotone g)
    {x : α} (hx : f x ≤ g x) (n : Nat) : f^[n] x ≤ g^[n] x := by
  refine path (fun k => f^[k] x ≤ g^[k] x) le_rfl ?_ n
  intro k ih
  rw [itStep f, itStep g]
  have h1 : f (f^[k] x) ≤ f (g^[k] x) := hf ih
  rw [commuteRight h] at h1
  have h2 := mapLEIterate hg hx k
  change g^[k] (f x) ≤ g^[k.succ] x at h2
  rw [itStep g] at h2
  exact le_trans h1 h2

theorem commuteIteratePosLT (h : Function.Commute f g) (hf : Monotone f) (hg : StrictMono g)
    {x : α} (hx : f x < g x) {n : Nat} (hn : 0<n) : f^[n] x < g^[n] x := by
  apply seqPosLTRight (f := f) (x := fun k => f^[k] x) (y := fun k => g^[k] x) hf hn
  · exact le_rfl
  · intro k _
    exact le_of_eq (itStep f k x)
  · intro k _
    rw [commuteRight h]
    exact mapLTIterate hg hx k

theorem commuteIteratePosLTPrime (h : Function.Commute f g) (hf : StrictMono f) (hg : Monotone g)
    {x : α} (hx : f x < g x) {n : Nat} (hn : 0<n) : f^[n] x < g^[n] x := by
  apply seqPosLTLeft (f := g) (x := fun k => f^[k] x) (y := fun k => g^[k] x) hg hn
  · exact le_rfl
  · intro k _
    have h' : Function.Commute g f := fun x => (h x).symm
    rw [commuteRight h']
    exact mapLTIterate hf hx k
  · intro k _
    exact le_of_eq (itStep g k x).symm
end Commuting
end Peanlib.CloudOrderIterate
