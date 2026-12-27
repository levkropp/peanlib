import GroupedPort
import Mathlib.Data.Nat.Cast.Basic
namespace Peanlib.CloudNatCastMapPrime
open Peanlib.CloudFinSuccOrder
universe u v w
-- Same actual finite invariant propagation as the already-verified prior
-- clean cast algebra module, isolated here to omit uncredited declarations.
theorem propagate (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, P n → P n.succ) (n : Nat) : P n := by
  cases n with
  | zero => exact h0
  | succ n =>
    let f : Fin (n+2) → Prop := fun i => P i.val
    have adjacent : ∀ i : Fin (n+1), f i.castSucc → f i.succ := fun i => hs i.val
    let a : Fin (n+2) := ⟨0,Nat.succ_pos _⟩
    let b : Fin (n+2) := ⟨n+1,Nat.lt_succ_self _⟩
    exact ((liftRelation (fun x y : Prop => x → y) (fun _ _ _ h k e => k (h e)) f).mpr
      adjacent a b (Nat.succ_pos n)) h0
-- Exact source binder order B,F,target monoid,A,source monoid.
theorem mapNatCastPrime {B : Type u} {F : Type v} [AddMonoidWithOne B]
    {A : Type w} [AddMonoidWithOne A] [FunLike F A B] [AddMonoidHomClass F A B]
    (f : F) (h : f 1 = 1) : ∀ n : Nat, f (n : A) = n := by
  intro n
  refine propagate (fun k => f (k : A) = (k : B)) ?_ ?_ n
  · rw [Nat.cast_zero, map_zero, Nat.cast_zero]
  · intro k ih
    rw [Nat.cast_succ, map_add, h, ih, Nat.cast_succ]
theorem mapOfNatPrime {B : Type u} {F : Type v} [AddMonoidWithOne B]
    {A : Type w} [AddMonoidWithOne A] [FunLike F A B] [AddMonoidHomClass F A B]
    (f : F) (h : f 1 = 1) (n : Nat) [Nat.AtLeastTwo n] :
    f (OfNat.ofNat n : A) = (OfNat.ofNat n : B) := mapNatCastPrime f h n
end Peanlib.CloudNatCastMapPrime
#print axioms Peanlib.CloudNatCastMapPrime.propagate
#print axioms Peanlib.CloudNatCastMapPrime.mapNatCastPrime
#print axioms Peanlib.CloudNatCastMapPrime.mapOfNatPrime
