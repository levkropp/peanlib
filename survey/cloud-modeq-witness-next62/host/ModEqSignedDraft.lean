import ModEqCancelDraft

namespace Peanlib.CloudModEqSigned
open Peanlib.CloudModEqTransport Peanlib.CloudGroupPower Peanlib.CloudNatCastMapPrime
universe u
variable {G : Type u} [inst : AddCommGroup G]
local instance cleanZero : Zero G := inst.toAddGroup.toAddMonoid.toZero
local instance cleanNeg : Neg G := inst.toDivisionAddCommMonoid.toSubtractionMonoid.toSubNegMonoid.toNeg
set_option maxHeartbeats 0

theorem signedDifference (p : G) (m n : Nat) :
    ∃ z : Int, z • p + n • p = m • p := by
  refine propagate (fun k => ∀ n : Nat, ∃ z : Int, z • p + n • p = k • p) ?_ ?_ m n
  · intro n
    cases n with
    | zero => exact ⟨(0 : Nat), by rw [natCastScalar, zero_nsmul, zero_add]⟩
    | succ n =>
      refine ⟨Int.negSucc n, ?_⟩
      rw [negSuccScalar, zero_nsmul, neg_add_cancel]
  · intro m ih n
    cases n with
    | zero =>
      refine ⟨(m.succ : Nat), ?_⟩
      rw [natCastScalar, zero_nsmul, add_zero]
    | succ n =>
      obtain ⟨z,hz⟩ := ih n
      exact ⟨z, by rw [succ_nsmul p n, succ_nsmul p m, ← add_assoc, hz]⟩

variable {p a b : G}

theorem toSigned (h : Rel p a b) : ∃ z : Int, z • p = b - a := by
  obtain ⟨m,n,h⟩ := h
  obtain ⟨z,hz⟩ := signedDifference p m n
  have he : z • p + a = b := by
    apply add_left_cancel (a := n • p)
    calc
      n • p + (z • p + a) = (z • p + n • p) + a := by
        rw [← add_assoc, add_comm (n • p) (z • p)]
      _ = m • p + a := congrArg (fun x => x + a) hz
      _ = n • p + b := h
  exact ⟨z, by rw [sub_eq_add_neg, ← he, add_assoc, add_neg_cancel, add_zero]⟩

theorem fromSigned (h : ∃ z : Int, z • p = b - a) : Rel p a b := by
  obtain ⟨z,h⟩ := h
  cases z with
  | ofNat n =>
    change (n : Int) • p = b - a at h
    rw [natCastScalar] at h
    refine ⟨n,0,?_⟩
    rw [h, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_nsmul, zero_add]
  | negSucc n =>
    rw [negSuccScalar] at h
    refine ⟨0,n+1,?_⟩
    rw [zero_nsmul, zero_add]
    calc
      a = (n+1) • p + (-((n+1) • p) + a) := by
        rw [← add_assoc, add_neg_cancel, zero_add]
      _ = (n+1) • p + ((b-a) + a) := by rw [h]
      _ = (n+1) • p + b := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem signedIff : Rel p a b ↔ ∃ z : Int, z • p = b - a :=
  ⟨toSigned, fromSigned⟩

theorem signedIffSwap : Rel p a b ↔ ∃ z : Int, b - a = z • p := by
  exact ⟨fun h => let ⟨z,hz⟩ := toSigned h; ⟨z,hz.symm⟩,
    fun ⟨z,hz⟩ => fromSigned ⟨z,hz.symm⟩⟩

theorem signedAddIff : Rel p a b ↔ ∃ z : Int, b = a + z • p := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := toSigned h
    refine ⟨z,?_⟩
    rw [hz,sub_eq_add_neg, ← add_assoc, add_comm a b, add_assoc, add_neg_cancel, add_zero]
  · intro ⟨z,hz⟩
    apply fromSigned
    refine ⟨z,?_⟩
    rw [hz,sub_eq_add_neg,add_comm a (z • p),add_assoc,add_neg_cancel,add_zero]

theorem signedZeroIff : Rel p a 0 ↔ ∃ z : Int, a = z • p := by
  have h : Rel p 0 a ↔ ∃ z : Int, a = z • p := by
    constructor
    · intro hh
      obtain ⟨z,hz⟩ := signedAddIff.mp hh
      exact ⟨z, hz.trans (zero_add _)⟩
    · intro ⟨z,hz⟩
      exact signedAddIff.mpr ⟨z, hz.trans (zero_add _).symm⟩
  constructor
  · intro ⟨m,n,e⟩
    exact h.mp ⟨n,m,e.symm⟩
  · intro he
    obtain ⟨m,n,e⟩ := h.mpr he
    exact ⟨n,m,e.symm⟩

theorem notSignedAddIff : (¬ Rel p a b) ↔ ∀ z : Int, b ≠ a + z • p :=
  ⟨fun hn z h => hn (signedAddIff.mpr ⟨z,h⟩),
   fun hn h => let ⟨z,hz⟩ := signedAddIff.mp h; hn z hz⟩

end Peanlib.CloudModEqSigned
