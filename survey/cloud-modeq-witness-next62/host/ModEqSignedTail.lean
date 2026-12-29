import ModEqSignedTransforms
namespace Peanlib.CloudModEqSignedTail
open Peanlib.CloudModEqTransport Peanlib.CloudModEqCancel Peanlib.CloudModEqSignedTransforms
universe u
set_option maxHeartbeats 0
variable {G : Type u} [inst : AddCommGroup G]
local instance cleanZero : Zero G := inst.toAddGroup.toAddMonoid.toZero
local instance cleanNeg : Neg G := inst.toDivisionAddCommMonoid.toSubtractionMonoid.toSubNegMonoid.toNeg
variable {p a b c : G}
private theorem reflRel (a : G) : Rel p a a := ⟨0,0,rfl⟩

private theorem negNatScalar (x : G) (n : Nat) : n • (-x) = -(n • x) := by
  let s := inst.toDivisionAddCommMonoid.toSubtractionMonoid
  refine Peanlib.CloudNatCastMapPrime.propagate (fun n => n • (-x) = -(n • x)) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul]
    exact (s.neg_eq_of_add 0 0 (zero_add _)).symm
  · intro n ih
    rw [succ_nsmul,ih,succ_nsmul,s.neg_add_rev,add_comm]

theorem negModulusForward (h : Rel (-p) a b) : Rel p a b := by
  obtain ⟨m,n,e⟩ := h
  rw [negNatScalar p m,negNatScalar p n] at e
  refine ⟨n,m,?_⟩
  calc
    n • p + a = (m • p + n • p) + (-(m • p) + a) := by
      rw [add_comm (m • p) (n • p), add_assoc, ← add_assoc (m • p) (-(m • p)) a,
        add_neg_cancel, zero_add]
    _ = (m • p + n • p) + (-(n • p) + b) :=
      congrArg (fun x => (m • p + n • p) + x) e
    _ = m • p + b := by
      rw [add_assoc, ← add_assoc (n • p) (-(n • p)) b, add_neg_cancel, zero_add]

theorem negModulusBackward (h : Rel p a b) : Rel (-p) a b := by
  apply negModulusForward (p := -p)
  rw [neg_neg]
  exact h

theorem negModulusIff : Rel (-p) a b ↔ Rel p a b :=
  ⟨negModulusForward,negModulusBackward⟩

private theorem addSubCancel (a b : G) : a + (b-a) = b := by
  rw [sub_eq_add_neg,← add_assoc,add_comm a b,add_assoc,add_neg_cancel,add_zero]

theorem translateRightLeft : Rel p a (b-c) ↔ Rel p (c+a) b := by
  have h := cancelLeftIff (p:=p) (c:=a) (d:=b-c) (reflRel (p:=p) c)
  rw [addSubCancel c b] at h
  exact h.symm

theorem translateRight : Rel p a (b-c) ↔ Rel p (a+c) b := by
  rw [add_comm a c]
  exact translateRightLeft

theorem translateLeftLeft : Rel p (a-b) c ↔ Rel p a (b+c) := by
  have h := cancelLeftIff (p:=p) (c:=a-b) (d:=c) (reflRel (p:=p) b)
  rw [addSubCancel b a] at h
  exact h.symm

theorem translateLeft : Rel p (a-b) c ↔ Rel p a (c+b) := by
  rw [add_comm c b]
  exact translateLeftLeft

theorem subZeroIff : Rel p (a-b) 0 ↔ Rel p a b := by
  have h := translateLeftLeft (p:=p) (a:=a) (b:=b) (c:=0)
  rw [add_zero] at h
  exact h

section ZeroModulus
variable {M : Type u} [AddCommMonoid M] {a b : M}
private theorem naturalScalarZero (n : Nat) : n • (0:M) = 0 := by
  refine Peanlib.CloudNatCastMapPrime.propagate (fun n => n • (0:M) = 0) ?_ ?_ n
  · exact zero_nsmul _
  · intro n ih
    rw [succ_nsmul,ih,zero_add]

theorem zeroModulusIff : Rel (0:M) a b ↔ a=b := by
  constructor
  · intro ⟨m,n,e⟩
    rw [naturalScalarZero m,naturalScalarZero n,zero_add,zero_add] at e
    exact e
  · intro e
    exact ⟨0,0,congrArg (fun x => 0 • (0:M) + x) e⟩
end ZeroModulus
end Peanlib.CloudModEqSignedTail
