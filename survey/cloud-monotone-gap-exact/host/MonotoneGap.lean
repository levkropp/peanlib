-- Independently stock-checked native order-transport proof.
-- Root import is immutable PA signed cross-sum gap certificate via native valuation.
import Exact
import IntArchPreorder
import Mathlib.Order.Monotone.Basic
namespace Peanlib.MonotoneGap
universe u
open Peanlib.IntOrderElim
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

-- Both native Nat endpoints are realized by the checked PA signed gap on nonnegative integers.
-- If Int.ofNat_* API names differ, use the stock zero-axiom constructor/representation bridge
-- from Exact/QuadDifference, never the target Mathlib proofs.
theorem natGapLE {a b:Nat} (h:a≤b) : ∃ k:Nat,a+k=b := by
  have h' : (Int.ofNat a) ≤ Int.ofNat b := by
    rw [← Peanlib.CheckedQuad.Difference.pos a,← Peanlib.CheckedQuad.Difference.pos b]
    apply (Peanlib.CheckedQuad.Difference.le _ _ _ _).mpr
    rw [Nat.add_zero,Nat.zero_add]
    exact h
  apply Peanlib.IntOrderElim.exactLE h'
  intro k e
  exact ⟨k, Int.ofNat.inj e⟩

theorem natGapLT {a b:Nat} (h:a<b) : ∃ k:Nat,a+k.succ=b := by
  have h' : (Int.ofNat a) < Int.ofNat b := by
    change (Int.ofNat a.succ) ≤ (Int.ofNat b)
    rw [← Peanlib.CheckedQuad.Difference.pos a.succ,← Peanlib.CheckedQuad.Difference.pos b]
    apply (Peanlib.CheckedQuad.Difference.le _ _ _ _).mpr
    rw [Nat.add_zero,Nat.zero_add]
    exact h
  apply Peanlib.IntOrderElim.exactLT h'
  intro k e
  exact ⟨k, Int.ofNat.inj e⟩

-- The actual finite witness induction, not arbitrary relation coding.
theorem natRelLT {β:Type u} (r:β→β→Prop) (tr:∀ {x y z},r x y→r y z→r x z)
    {f:Nat→β} {a:Nat} (h:∀ n,a≤n→r (f n) (f (n+1))) {b c:Nat}
    (hab:a≤b) (hbc:b<c) : r (f b) (f c) := by
  obtain ⟨k,e⟩:=natGapLT hbc
  subst c
  clear hbc
  induction k with
  | zero => exact h b hab
  | succ k ih =>
    exact tr ih (h (b+k.succ) (Nat.le_trans hab (Nat.le_add_right b _)))

theorem natRelLE {β:Type u} (r:β→β→Prop)
    (rf:∀ x,r x x) (tr:∀ {x y z},r x y→r y z→r x z)
    {f:Nat→β} {a:Nat} (h:∀ n,a≤n→r (f n) (f (n+1))) {b c:Nat}
    (hab:a≤b) (hbc:b≤c) : r (f b) (f c) := by
  obtain ⟨k,e⟩:=natGapLE hbc
  subst c
  clear hbc
  induction k with
  | zero => exact rf _
  | succ k ih =>
    exact tr ih (h (b+k) (Nat.le_trans hab (Nat.le_add_right b _)))

theorem nat_rel_of_forall_rel_succ_of_le_of_lt {β:Type u}
    (r:β→β→Prop) [IsTrans β r] {f:Nat→β} {a:Nat}
    (h:∀ n,a≤n→r (f n) (f (n+1))) ⦃b c:Nat⦄ (hab:a≤b) (hbc:b<c) : r (f b) (f c) :=
  natRelLT r (fun h₁ h₂ => _root_.trans h₁ h₂) h hab hbc

theorem nat_rel_of_forall_rel_succ_of_le_of_le {β:Type u}
    (r:β→β→Prop) [Std.Refl r] [IsTrans β r] {f:Nat→β} {a:Nat}
    (h:∀ n,a≤n→r (f n) (f (n+1))) ⦃b c:Nat⦄ (hab:a≤b) (hbc:b≤c) : r (f b) (f c) :=
  natRelLE r (fun x=>_root_.refl x) (fun h₁ h₂=>_root_.trans h₁ h₂) h hab hbc

theorem nat_rel_of_forall_rel_succ_of_lt {β:Type u}
    (r:β→β→Prop) [IsTrans β r] {f:Nat→β}
    (h:∀ n,r (f n) (f (n+1))) ⦃a b:Nat⦄ (hab:a<b) : r (f a) (f b) :=
  nat_rel_of_forall_rel_succ_of_le_of_lt r (fun n _=>h n) (Nat.le_refl a) hab

theorem nat_rel_of_forall_rel_succ_of_le {β:Type u}
    (r:β→β→Prop) [Std.Refl r] [IsTrans β r] {f:Nat→β}
    (h:∀ n,r (f n) (f (n+1))) ⦃a b:Nat⦄ (hab:a≤b) : r (f a) (f b) :=
  nat_rel_of_forall_rel_succ_of_le_of_le r (fun n _=>h n) (Nat.le_refl a) hab

-- Preserve arbitrary supplied preorder and function, no global coding of α.
theorem monotone_nat_of_le_succ {α:Type u} [Preorder α] {f:Nat→α}
    (hf:∀ n,f n≤f (n+1)) : Monotone f :=
  fun a b h => natRelLE (·≤·) (fun _=>le_rfl) (fun h₁ h₂=>le_trans h₁ h₂) (fun n _=>hf n) (Nat.le_refl a) h

theorem antitone_nat_of_succ_le {α:Type u} [Preorder α] {f:Nat→α}
    (hf:∀ n,f (n+1)≤f n) : Antitone f :=
  fun a b h => natRelLE (·≥·) (fun _=>le_rfl) (fun h₁ h₂=>le_trans h₂ h₁) (fun n _=>hf n) (Nat.le_refl a) h

theorem strictMono_nat_of_lt_succ {α:Type u} [Preorder α] {f:Nat→α}
    (hf:∀ n,f n<f (n+1)) : StrictMono f :=
  fun a b h => natRelLT (·<·) (fun h₁ h₂=>lt_trans h₁ h₂) (fun n _=>hf n) (Nat.le_refl a) h

theorem strictAnti_nat_of_succ_lt {α:Type u} [Preorder α] {f:Nat→α}
    (hf:∀ n,f (n+1)<f n) : StrictAnti f :=
  fun a b h => natRelLT (·>·) (fun h₁ h₂=>lt_trans h₂ h₁) (fun n _=>hf n) (Nat.le_refl a) h

theorem monotone_add_nat_of_le_succ {α:Type u} [Preorder α] {f:Nat→α} {k:Nat}
    (hf:∀ n≥k,f n≤f (n+1)) : Monotone (fun n=>f (n+k)) :=
  fun a b h => natRelLE (·≤·) (fun _=>le_rfl) (fun h₁ h₂=>le_trans h₁ h₂) hf (Nat.le_add_left _ _) (Nat.add_le_add_right h _)

theorem antitone_add_nat_of_succ_le {α:Type u} [Preorder α] {f:Nat→α} {k:Nat}
    (hf:∀ n≥k,f (n+1)≤f n) : Antitone (fun n=>f (n+k)) :=
  fun a b h => natRelLE (·≥·) (fun _=>le_rfl) (fun h₁ h₂=>le_trans h₂ h₁) hf (Nat.le_add_left _ _) (Nat.add_le_add_right h _)

theorem monotoneOn_nat_Ici_of_le_succ {α:Type u} [Preorder α] {f:Nat→α} {k:Nat}
    (hf:∀ n≥k,f n≤f (n+1)) : MonotoneOn f { x | k≤x } :=
  fun a ha b _ h=>natRelLE (·≤·) (fun _=>le_rfl) (fun h₁ h₂=>le_trans h₁ h₂) hf ha h

theorem antitoneOn_nat_Ici_of_succ_le {α:Type u} [Preorder α] {f:Nat→α} {k:Nat}
    (hf:∀ n≥k,f (n+1)≤f n) : AntitoneOn f { x | k≤x } :=
  fun a ha b _ h=>natRelLE (·≥·) (fun _=>le_rfl) (fun h₁ h₂=>le_trans h₂ h₁) hf ha h

theorem offsetWitness {k a b:Nat}(ha:k≤a)(hb:a≤b) :
    ∃ i j:Nat,i+k=a ∧ j+k=b ∧ i≤j := by
  obtain ⟨i,ei⟩:=natGapLE ha
  obtain ⟨g,eg⟩:=natGapLE hb
  refine ⟨i,i+g,(Nat.add_comm _ _).trans ei,?_,Nat.le_add_right _ _⟩
  calc
    i+g+k = i+k+g := Nat.add_right_comm _ _ _
    _ = a+g := congrArg (·+g) ((Nat.add_comm _ _).trans ei)
    _ = b := eg


theorem monotone_add_nat_iff_monotoneOn_nat_Ici {α:Type u} [Preorder α] {f:Nat→α}{k:Nat} :
    Monotone (fun n=>f (n+k)) ↔ MonotoneOn f { x | k≤x } := by
  constructor
  · intro h a ha b _ e
    obtain ⟨i,j,ei,ej,hij⟩:=offsetWitness ha e
    rw [← ei,← ej]
    exact h hij
  · intro h a b e
    exact h (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.add_le_add_right e _)

theorem antitone_add_nat_iff_antitoneOn_nat_Ici {α:Type u} [Preorder α] {f:Nat→α}{k:Nat} :
    Antitone (fun n=>f (n+k)) ↔ AntitoneOn f { x | k≤x } := by
  constructor
  · intro h a ha b _ e
    obtain ⟨i,j,ei,ej,hij⟩:=offsetWitness ha e
    rw [← ei,← ej]
    exact h hij
  · intro h a b e
    exact h (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.add_le_add_right e _)

open Peanlib.CheckedQuad.Difference in
theorem addNatCF (a:Int) (k:Nat) : a+Int.ofNat k=value ((reprPair a).1+k) (reprPair a).2 := by
  conv_lhs => rw [← reprEq a,← pos k,← add,Nat.add_zero]

theorem addZeroCF (a:Int) : a+0=a := by
  change a+Int.ofNat 0=a
  exact (addNatCF a 0).trans (reprEq a)

open Peanlib.CheckedQuad.Difference in
theorem addSuccCF (a:Int) (k:Nat) : a+Int.ofNat k.succ=(a+Int.ofNat k)+1 := by
  calc
    a+Int.ofNat k.succ = value ((reprPair a).1+k.succ) (reprPair a).2 := addNatCF a _
    _ = value (((reprPair a).1+k)+1) (reprPair a).2 := rfl
    _ = value ((reprPair a).1+k) (reprPair a).2 + value 1 0 := by
      rw [← add,Nat.add_zero]
      rfl
    _ = (a+Int.ofNat k)+1 := by
      rw [pos,← addNatCF]
      rfl

theorem intRelLT {β:Type u} (r:β→β→Prop) (tr:∀ {x y z},r x y→r y z→r x z)
    {f:Int→β} (h:∀ n,r (f n) (f (n+1))) {a b:Int} (hab:a<b) : r (f a) (f b) := by
  apply Peanlib.IntOrderElim.exactLT hab
  intro k e
  subst b
  clear hab
  induction k with
  | zero => exact h a
  | succ k ih =>
    change r (f a) (f (a + Int.ofNat k.succ.succ))
    rw [addSuccCF]
    exact tr ih (h _)

theorem intRelLE {β:Type u} (r:β→β→Prop) (rf:∀ x,r x x)
    (tr:∀ {x y z},r x y→r y z→r x z) {f:Int→β}
    (h:∀ n,r (f n) (f (n+1))) {a b:Int} (hab:a≤b) : r (f a) (f b) := by
  apply Peanlib.IntOrderElim.exactLE hab
  intro k e
  subst b
  clear hab
  induction k with
  | zero =>
    change r (f a) (f (a + 0))
    rw [addZeroCF]
    exact rf _
  | succ k ih =>
    change r (f a) (f (a + Int.ofNat k.succ))
    rw [addSuccCF]
    exact tr ih (h _)

theorem int_rel_of_forall_rel_succ_of_lt {β:Type u}
    (r:β→β→Prop) [IsTrans β r] {f:Int→β}
    (h:∀ n,r (f n) (f (n+1))) ⦃a b:Int⦄ (hab:a<b) : r (f a) (f b) :=
  intRelLT r (fun h₁ h₂=>_root_.trans h₁ h₂) h hab

theorem int_rel_of_forall_rel_succ_of_le {β:Type u}
    (r:β→β→Prop) [Std.Refl r] [IsTrans β r] {f:Int→β}
    (h:∀ n,r (f n) (f (n+1))) ⦃a b:Int⦄ (hab:a≤b) : r (f a) (f b) :=
  intRelLE r (fun x=>_root_.refl x) (fun h₁ h₂=>_root_.trans h₁ h₂) h hab

theorem monotone_int_of_le_succ {α:Type u} [Preorder α] {f:Int→α}
    (hf:∀ n,f n≤f (n+1)) : @Monotone Int α Peanlib.IntArchimedean.preorderCF ‹Preorder α› f :=
  fun a b h=>intRelLE (·≤·) (fun _=>le_rfl) (fun h₁ h₂=>le_trans h₁ h₂) hf h

theorem antitone_int_of_succ_le {α:Type u} [Preorder α] {f:Int→α}
    (hf:∀ n,f (n+1)≤f n) : @Antitone Int α Peanlib.IntArchimedean.preorderCF ‹Preorder α› f :=
  fun a b h=>intRelLE (·≥·) (fun _=>le_rfl) (fun h₁ h₂=>le_trans h₂ h₁) hf h

theorem strictMono_int_of_lt_succ {α:Type u} [Preorder α] {f:Int→α}
    (hf:∀ n,f n<f (n+1)) : @StrictMono Int α Peanlib.IntArchimedean.preorderCF ‹Preorder α› f :=
  fun a b h=>intRelLT (·<·) (fun h₁ h₂=>lt_trans h₁ h₂) hf h

theorem strictAnti_int_of_succ_lt {α:Type u} [Preorder α] {f:Int→α}
    (hf:∀ n,f (n+1)<f n) : @StrictAnti Int α Peanlib.IntArchimedean.preorderCF ‹Preorder α› f :=
  fun a b h=>intRelLT (·>·) (fun h₁ h₂=>lt_trans h₂ h₁) hf h

end Peanlib.MonotoneGap
