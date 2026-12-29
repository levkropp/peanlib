import ModEqCancelDraft
namespace Peanlib.CloudModEqMap
open Peanlib.CloudModEqTransport Peanlib.CloudNatCastMapPrime
universe u v w
set_option maxHeartbeats 0

variable {M : Type u} [AddCommMonoid M] {a b p : M} {N : Type v} {F : Type w}
  [AddCommMonoid N] [FunLike F M N] [AddMonoidHomClass F M N]

theorem mapScalar (f : F) (x : M) (n : Nat) : f (n • x) = n • f x := by
  refine propagate (fun k => f (k • x) = k • f x) ?_ ?_ n
  · rw [zero_nsmul, map_zero, zero_nsmul]
  · intro k hk
    rw [succ_nsmul, map_add, hk, succ_nsmul]

theorem mapRel (f : F) (h : Rel p a b) :
    Rel (f p) (f a) (f b) := by
  obtain ⟨m, n, h⟩ := h
  refine ⟨m, n, ?_⟩
  have e := congrArg (fun x : M => f x) h
  rw [map_add, map_add, mapScalar, mapScalar] at e
  exact e

theorem mapRelIff (f : F) (hf : Function.Injective f) :
    Rel (f p) (f a) (f b) ↔ Rel p a b := by
  constructor
  · intro h
    obtain ⟨m, n, h⟩ := h
    refine ⟨m, n, hf ?_⟩
    rw [map_add, map_add, mapScalar, mapScalar]
    exact h
  · exact mapRel f
end Peanlib.CloudModEqMap
