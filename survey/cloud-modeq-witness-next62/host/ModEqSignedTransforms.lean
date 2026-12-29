-- Draft only: validate zero axioms, full original types and actual PA dependencies.
import ModEqSignedDraft
namespace Peanlib.CloudModEqSignedTransforms
open Peanlib.CloudModEqTransport Peanlib.CloudModEqCancel Peanlib.CloudModEqSigned
universe u
variable {G : Type u} [inst : AddCommGroup G]
local instance cleanZero : Zero G := inst.toAddGroup.toAddMonoid.toZero
local instance cleanNeg : Neg G := inst.toDivisionAddCommMonoid.toSubtractionMonoid.toSubNegMonoid.toNeg
variable {p a a₁ a₂ b b₁ b₂ c : G} {z : Int}
set_option maxHeartbeats 0

private theorem rflRel (a : G) : Rel p a a := ⟨0,0,rfl⟩
private theorem symmRel (h : Rel p a b) : Rel p b a :=
  let ⟨m,n,e⟩ := h; ⟨n,m,e.symm⟩

theorem negRel (h : Rel p a b) : Rel p (-a) (-b) := by
  have he : Rel p (a + (-a)) (b + (-b)) := by
    rw [add_neg_cancel,add_neg_cancel]
    exact rflRel 0
  exact cancelLeft h he

theorem negRelIff : Rel p (-a) (-b) ↔ Rel p a b := by
  constructor
  · intro h
    have h' := negRel h
    rw [neg_neg,neg_neg] at h'
    exact h'
  · exact negRel

theorem negRelForward : Rel p (-a) (-b) → Rel p a b := negRelIff.mp

theorem modSub (a b : G) : Rel (b-a) a b := by
  apply signedAddIff.mpr
  refine ⟨1,?_⟩
  rw [show (1:Int) = (1:Nat) by rfl, Peanlib.CloudGroupPower.natCastScalar, one_nsmul,
    sub_eq_add_neg, ← add_assoc, add_comm a b, add_assoc, add_neg_cancel, add_zero]

theorem signedScalarZero (z : Int) : Rel p (z • p) 0 := by
  exact symmRel (signedAddIff.mpr ⟨z, (zero_add _).symm⟩)

theorem signedShiftRight (z : Int) : Rel p (a + z • p) a := by
  have h := addRel (rflRel (p:=p) a) (signedScalarZero (p:=p) z)
  rw [add_zero] at h
  exact h

theorem signedShiftLeft (z : Int) : Rel p (z • p + a) a := by
  rw [add_comm (z • p) a]
  exact signedShiftRight z

theorem signedShiftRightRel (z : Int) (h : Rel p a b) : Rel p (a + z • p) b :=
  transRel (signedShiftRight z) h

theorem signedShiftLeftRel (z : Int) (h : Rel p a b) : Rel p (z • p + a) b :=
  transRel (signedShiftLeft z) h

theorem subIffLeft (h : Rel p a₁ b₁) :
    Rel p (a₁-a₂) (b₁-b₂) ↔ Rel p a₂ b₂ := by
  constructor
  · intro hh
    rw [sub_eq_add_neg,sub_eq_add_neg] at hh
    exact negRelIff.mp (cancelLeft h hh)
  · intro hh
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact addRel h (negRel hh)

theorem subIffRight (h : Rel p a₂ b₂) :
    Rel p (a₁-a₂) (b₁-b₂) ↔ Rel p a₁ b₁ := by
  constructor
  · intro hh
    rw [sub_eq_add_neg,sub_eq_add_neg] at hh
    exact cancelRight (negRel h) hh
  · intro hh
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact addRel hh (negRel h)

theorem subRel (h₁ : Rel p a₁ b₁) (h₂ : Rel p a₂ b₂) :
    Rel p (a₁-a₂) (b₁-b₂) := (subIffLeft h₁).mpr h₂

theorem subCancelLeft (h : Rel p a₁ b₁) :
    Rel p (a₁-a₂) (b₁-b₂) → Rel p a₂ b₂ := (subIffLeft h).mp

theorem subCancelRight (h : Rel p a₂ b₂) :
    Rel p (a₁-a₂) (b₁-b₂) → Rel p a₁ b₁ := (subIffRight h).mp

theorem subLeft (c : G) (h : Rel p a b) : Rel p (c-a) (c-b) :=
  subRel (rflRel c) h

theorem subRight (c : G) (h : Rel p a b) : Rel p (a-c) (b-c) :=
  subRel h (rflRel c)

theorem subLeftCancelSame (c : G) : Rel p (c-a) (c-b) → Rel p a b :=
  subCancelLeft (rflRel c)

theorem subRightCancelSame (c : G) : Rel p (a-c) (b-c) → Rel p a b :=
  subCancelRight (rflRel c)
end Peanlib.CloudModEqSignedTransforms
