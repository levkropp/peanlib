-- Draft only. No source or coverage credit until independent official stock gates.
import ModEqTransportDraft

namespace Peanlib.CloudModEqCancel
open Peanlib.CloudModEqTransport Peanlib.CloudGroupPower
universe u
set_option maxHeartbeats 0

section Monoid
variable {M : Type u} [AddCommMonoid M] {a b c d p : M}

private theorem reflWitness (a : M) : Rel p a a := ⟨0, 0, rfl⟩

theorem plusLeft (c : M) (h : Rel p a b) :
    Rel p (c + a) (c + b) :=
  addRel (reflWitness c) h

theorem plusRight (c : M) (h : Rel p a b) :
    Rel p (a + c) (b + c) :=
  addRel h (reflWitness c)
end Monoid

section Cancellation
variable {M : Type u} [AddCancelCommMonoid M] {a b c d p : M}

theorem cancelLeft (h : Rel p a b) (hadd : Rel p (a + c) (b + d)) :
    Rel p c d := by
  obtain ⟨k, l, hk⟩ := h
  obtain ⟨m, n, hm⟩ := hadd
  refine ⟨m + l, n + k, ?_⟩
  apply add_right_cancel (b := a)
  calc
    (m + l) • p + c + a = l • p + (m • p + (a + c)) := by
      rw [addScalar, add_assoc, add_comm c a, ← add_assoc (m • p), add_comm (m • p) (l • p), add_assoc, add_assoc (m • p) a c]
    _ = l • p + (n • p + (b + d)) := congrArg (fun x => l • p + x) hm
    _ = n • p + (l • p + b) + d := by
      rw [← add_assoc (n • p) b d, ← add_assoc (l • p) (n • p + b) d,
        ← add_assoc (l • p) (n • p) b, add_comm (l • p) (n • p), add_assoc, add_assoc (n • p) (l • p) (b+d), ← add_assoc (l • p) b d, ← add_assoc (n • p) (l • p+b) d]
    _ = n • p + (k • p + a) + d := by rw [← hk]
    _ = (n + k) • p + d + a := by
      rw [addScalar, ← add_assoc (n • p) (k • p) a, add_assoc ((n • p)+(k • p)) a d,
        add_comm a d, ← add_assoc]

theorem cancelLeftIff (h : Rel p a b) :
    Rel p (a + c) (b + d) ↔ Rel p c d :=
  ⟨cancelLeft h, addRel h⟩

theorem cancelRight (h : Rel p c d) (hadd : Rel p (a + c) (b + d)) :
    Rel p a b := by
  rw [add_comm a c, add_comm b d] at hadd
  exact cancelLeft h hadd

theorem cancelRightIff (h : Rel p c d) :
    Rel p (a + c) (b + d) ↔ Rel p a b :=
  ⟨cancelRight h, fun h' => addRel h' h⟩

theorem cancelLeftSame (c : M) :
    Rel p (c + a) (c + b) → Rel p a b :=
  cancelLeft (reflWitness c)

theorem cancelRightSame (c : M) :
    Rel p (a + c) (b + c) → Rel p a b :=
  cancelRight (reflWitness c)

theorem zeroRightIff : Rel p (a + b) a ↔ Rel p b 0 := by
  have h := cancelLeftIff (p := p) (c := b) (d := 0) (reflWitness (p := p) a)
  rw [add_zero] at h
  exact h

theorem zeroLeftIff : Rel p (a + b) b ↔ Rel p a 0 := by
  rw [add_comm a b]
  exact zeroRightIff
end Cancellation
end Peanlib.CloudModEqCancel
