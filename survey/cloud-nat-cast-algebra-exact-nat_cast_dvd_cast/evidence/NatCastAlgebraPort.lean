import GroupedPort
import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Data.Nat.Cast.Basic

namespace Peanlib.CloudNatCastAlgebra
open Peanlib.CloudFinSuccOrder
universe u v w
set_option linter.unusedSectionVars false

-- Arithmetical transport along a complete finite prefix: any adjacent
-- step of an invariant extends from index zero to an arbitrary index n.
-- The checked PA predecessor theorem is used in liftRelation to transport
-- the strict index chain. There is no fixed bound or type specialization.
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

section Add
variable {α : Type u} [AddMonoidWithOne α]
theorem castAdd (m n : Nat) : ((m+n : Nat) : α) = (m : α) + n := by
  refine propagate (fun k => ((m+k : Nat) : α) = (m : α) + k) ?_ ?_ n
  · rw [Nat.add_zero, Nat.cast_zero, add_zero]
  · intro k ih
    rw [Nat.add_succ, Nat.cast_succ, ih, Nat.cast_succ, add_assoc]

theorem castOneAdd (n : Nat) : ((1+n : Nat) : α) = 1 + (n : α) := by
  rw [castAdd, Nat.cast_one]

theorem addCommuteCast (m n : Nat) : AddCommute (m : α) (n : α) := by
  change (m : α) + n = (n : α) + m
  rw [← castAdd, ← castAdd, Nat.add_comm]

theorem addCommuteOne (n : Nat) : AddCommute (n : α) 1 := by
  rw [← (Nat.cast_one (R:=α))]
  exact addCommuteCast n 1

theorem castAddComm (m n : Nat) : (m : α) + n = (n : α) + m :=
  addCommuteCast m n

theorem castAddOneComm (n : Nat) : (n : α) + 1 = 1 + (n : α) :=
  addCommuteOne n

theorem evenCast {n : Nat} (hn : Even n) : Even (n : α) := by
  obtain ⟨k,hk⟩ := hn
  refine ⟨(k : α),?_⟩
  rw [hk]
  exact castAdd k k
end Add

section NonAssoc
variable {α : Type u} [NonAssocSemiring α]
theorem castMul (m n : Nat) : ((m*n : Nat) : α) = (m : α) * n := by
  refine propagate (fun k => ((m*k : Nat) : α) = (m : α) * k) ?_ ?_ n
  · rw [Nat.mul_zero, Nat.cast_zero, mul_zero]
  · intro k ih
    rw [Nat.mul_succ, castAdd, ih, Nat.cast_succ, mul_add, mul_one]

theorem nsmulRight (a : α) (n : Nat) : n • a = a * n := by
  refine propagate (fun k => k • a = a * k) ?_ ?_ n
  · rw [zero_nsmul, Nat.cast_zero, mul_zero]
  · intro k ih
    rw [succ_nsmul, ih, Nat.cast_succ, mul_add, mul_one]

theorem castCommute (n : Nat) (x : α) : Commute (n : α) x := by
  refine propagate (fun k => Commute (k : α) x) ?_ ?_ n
  · change ((0 : Nat) : α) * x = x * ((0 : Nat) : α)
    rw [Nat.cast_zero, zero_mul, mul_zero]
  · intro k ih
    change (k.succ : α) * x = x * (k.succ : α)
    change (k : α) * x = x * k at ih
    rw [Nat.cast_succ, add_mul, mul_add, ih, one_mul, mul_one]

theorem ofNatLeft (n : Nat) [Nat.AtLeastTwo n] (x : α) : Commute (OfNat.ofNat n : α) x :=
  castCommute n x

theorem castComm (n : Nat) (x : α) : (n : α) * x = x * n := castCommute n x

theorem commuteCast (x : α) (n : Nat) : Commute x (n : α) := (castCommute n x).symm

theorem ofNatRight (x : α) (n : Nat) [Nat.AtLeastTwo n] : Commute x (OfNat.ofNat n : α) :=
  commuteCast x n

theorem ofNatNsmul (n : Nat) [Nat.AtLeastTwo n] (a : α) :
    (OfNat.ofNat n : Nat) • a = (OfNat.ofNat n : α) * a :=
  (nsmulRight a n).trans (commuteCast a n)
end NonAssoc

section Semiring
variable {α : Type u} [Semiring α]
theorem castPow (m : Nat) : ∀ n : Nat, ((m^n : Nat) : α) = (m : α)^n := by
  intro n
  refine propagate (fun k => ((m^k : Nat) : α) = (m : α)^k) ?_ ?_ n
  · rw [Nat.pow_zero, pow_zero, Nat.cast_one]
  · intro k ih
    rw [Nat.pow_succ, castMul, ih, pow_succ]

theorem castDvd {m n : Nat} (h : m ∣ n) : (m : α) ∣ (n : α) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨(k : α),?_⟩
  rw [hk]
  exact castMul m k

variable {a x y : α}
theorem semiMulRight (h : SemiconjBy a x y) (n : Nat) :
    SemiconjBy a (n*x) (n*y) := by
  change a*x = y*a at h
  change a*((n : α)*x) = ((n : α)*y)*a
  calc
    a*((n : α)*x) = (a*n)*x := (mul_assoc _ _ _).symm
    _ = ((n : α)*a)*x := congrArg (fun t : α => t*x) (commuteCast a n)
    _ = (n : α)*(a*x) := mul_assoc _ _ _
    _ = (n : α)*(y*a) := congrArg (fun t : α => (n : α)*t) h
    _ = ((n : α)*y)*a := (mul_assoc _ _ _).symm

theorem semiMulLeft (h : SemiconjBy a x y) (n : Nat) :
    SemiconjBy (n*a) x y := by
  change a*x = y*a at h
  change ((n : α)*a)*x = y*((n : α)*a)
  calc
    ((n : α)*a)*x = (n : α)*(a*x) := mul_assoc _ _ _
    _ = (n : α)*(y*a) := congrArg (fun t : α => (n : α)*t) h
    _ = ((n : α)*y)*a := (mul_assoc _ _ _).symm
    _ = (y*n)*a := congrArg (fun t : α => t*a) (castCommute n y)
    _ = y*((n : α)*a) := mul_assoc _ _ _

theorem semiMulBoth (h : SemiconjBy a x y) (m n : Nat) :
    SemiconjBy (m*a) (n*x) (n*y) := semiMulRight (semiMulLeft h m) n

theorem commuteMulRight {a b : α} (h : Commute a b) (n : Nat) : Commute a (n*b) :=
  semiMulRight h n

theorem commuteMulLeft {a b : α} (h : Commute a b) (n : Nat) : Commute (n*a) b :=
  semiMulLeft h n

theorem commuteMulBoth {a b : α} (h : Commute a b) (m n : Nat) : Commute (m*a) (n*b) :=
  semiMulBoth h m n

theorem selfMulRight (a : α) (n : Nat) : Commute a (n*a) := commuteMulRight (show Commute a a from rfl) n

theorem selfMulLeft (a : α) (n : Nat) : Commute (n*a) a := commuteMulLeft (show Commute a a from rfl) n

theorem selfMulBoth (a : α) (m n : Nat) : Commute (m*a) (n*a) :=
  commuteMulBoth (show Commute a a from rfl) m n
end Semiring

section AddMap
variable {A : Type u} {B : Type v} {F : Type w}
theorem eqNatCastPrime [FunLike F Nat A] [AddMonoidWithOne A] [AddMonoidHomClass F Nat A]
    (f : F) (h1 : f 1 = 1) : ∀ n : Nat, f n = n := by
  intro n
  refine propagate (fun k => f k = (k : A)) ?_ ?_ n
  · rw [map_zero, Nat.cast_zero]
  · intro k ih
    change f (k+1) = (k.succ : A)
    rw [map_add, h1, ih, Nat.cast_succ]

theorem mapNatCastPrime [AddMonoidWithOne B] [AddMonoidWithOne A] [FunLike F A B]
    [AddMonoidHomClass F A B] (f : F) (h : f 1 = 1) : ∀ n : Nat, f (n : A) = n := by
  intro n
  refine propagate (fun k => f (k : A) = (k : B)) ?_ ?_ n
  · rw [Nat.cast_zero, map_zero, Nat.cast_zero]
  · intro k ih
    rw [Nat.cast_succ, map_add, h, ih, Nat.cast_succ]

theorem mapOfNatPrime [AddMonoidWithOne B] [AddMonoidWithOne A] [FunLike F A B]
    [AddMonoidHomClass F A B] (f : F) (h : f 1 = 1) (n : Nat) [Nat.AtLeastTwo n] :
    f (OfNat.ofNat n : A) = (OfNat.ofNat n : B) := mapNatCastPrime f h n
end AddMap

section RingMap
variable {R : Type u} {S : Type v} {F : Type w}
theorem eqNatCast [NonAssocSemiring R] [FunLike F Nat R] [RingHomClass F Nat R] (f : F) :
    ∀ n : Nat, f n = (n : R) := eqNatCastPrime f (map_one f)

theorem mapNatCast [NonAssocSemiring R] [NonAssocSemiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) : ∀ n : Nat, f (n : R) = n :=
  mapNatCastPrime f (map_one f)

theorem mapOfNat [NonAssocSemiring R] [NonAssocSemiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (n : Nat) [Nat.AtLeastTwo n] :
    f (OfNat.ofNat n : R) = (OfNat.ofNat n : S) := mapNatCast f n
end RingMap

end Peanlib.CloudNatCastAlgebra
#print axioms Peanlib.CloudNatCastAlgebra.castAdd
#print axioms Peanlib.CloudNatCastAlgebra.castOneAdd
#print axioms Peanlib.CloudNatCastAlgebra.addCommuteCast
#print axioms Peanlib.CloudNatCastAlgebra.addCommuteOne
#print axioms Peanlib.CloudNatCastAlgebra.castAddComm
#print axioms Peanlib.CloudNatCastAlgebra.castAddOneComm
#print axioms Peanlib.CloudNatCastAlgebra.evenCast
#print axioms Peanlib.CloudNatCastAlgebra.castMul
#print axioms Peanlib.CloudNatCastAlgebra.nsmulRight
#print axioms Peanlib.CloudNatCastAlgebra.castCommute
#print axioms Peanlib.CloudNatCastAlgebra.ofNatLeft
#print axioms Peanlib.CloudNatCastAlgebra.castComm
#print axioms Peanlib.CloudNatCastAlgebra.commuteCast
#print axioms Peanlib.CloudNatCastAlgebra.ofNatRight
#print axioms Peanlib.CloudNatCastAlgebra.ofNatNsmul
#print axioms Peanlib.CloudNatCastAlgebra.castPow
#print axioms Peanlib.CloudNatCastAlgebra.castDvd
#print axioms Peanlib.CloudNatCastAlgebra.semiMulRight
#print axioms Peanlib.CloudNatCastAlgebra.semiMulLeft
#print axioms Peanlib.CloudNatCastAlgebra.semiMulBoth
#print axioms Peanlib.CloudNatCastAlgebra.commuteMulRight
#print axioms Peanlib.CloudNatCastAlgebra.commuteMulLeft
#print axioms Peanlib.CloudNatCastAlgebra.commuteMulBoth
#print axioms Peanlib.CloudNatCastAlgebra.selfMulRight
#print axioms Peanlib.CloudNatCastAlgebra.selfMulLeft
#print axioms Peanlib.CloudNatCastAlgebra.selfMulBoth
#print axioms Peanlib.CloudNatCastAlgebra.eqNatCastPrime
#print axioms Peanlib.CloudNatCastAlgebra.mapNatCastPrime
#print axioms Peanlib.CloudNatCastAlgebra.mapOfNatPrime
#print axioms Peanlib.CloudNatCastAlgebra.eqNatCast
#print axioms Peanlib.CloudNatCastAlgebra.mapNatCast
#print axioms Peanlib.CloudNatCastAlgebra.mapOfNat
