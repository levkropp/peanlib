import Replay
import GraphBridge
import Lean.Util.CollectAxioms
import Mathlib.NumberTheory.EllipticDivisibilitySequence
namespace Peanlib.EDSPilot
open Peanlib.Compare
theorem halfTwice (n : Nat) : (2*n)/2=n := by
  have hEven : (∀ k : Nat, (2*n=k+k)→False)→False := fun no => no n (Nat.two_mul n)
  have hq : nQuot (2*n) 2 ((2*n)/2) := (ndivIff _ _ _).mpr rfl
  have he := Replay.exportedNegative (2*n) hEven ((2*n)/2) hq
  exact Nat.eq_of_mul_eq_mul_left (by decide) he

theorem twiceIntHalf (a : Int) : (2*a).tdiv 2=a := by
  cases a with
  | ofNat n =>
    change Int.ofNat ((2*n)/2) = Int.ofNat n
    exact congrArg Int.ofNat (halfTwice n)
  | negSucc n =>
    change -(Int.ofNat ((2*(n+1))/2)) = Int.negSucc n
    rw [halfTwice]
    rfl

theorem intDouble (a : Int) : 2*a=a+a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.two_mul n)
  | negSucc n =>
    change -(Int.ofNat (2*(n+1))) = Int.negSucc (n+n+1)
    rw [Nat.two_mul, Nat.add_succ, Nat.succ_add]
    rfl

theorem intSelfSub (a:Int) : a-a=0 := by
  have hn (n:Nat) : Int.subNatNat n n = 0 := by
    unfold Int.subNatNat
    rw [Nat.sub_self]
    rfl
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact hn (n+1)
  | negSucc n => exact hn (n+1)

universe u
theorem atomSame {R:Type u} [CommRing R] (W:Int→R) (a:Int) :
    IsEllipticNet.atom W a a = W a * W 0 := by
  unfold IsEllipticNet.atom
  rw [←intDouble,twiceIntHalf,intSelfSub]
  rfl
open IsEllipticNet
theorem atomRelSame12 {R:Type u} [CommRing R] (W:Int→R) (a b c:Int) :
    atomRel W a a b c = W a * W 0 * atom W b c := by
  unfold atomRel
  rw [atomSame, mul_comm (atom W a c) (atom W a b), sub_add_cancel]

theorem atomRelSame23 {R:Type u} [CommRing R] (W:Int→R) (a b c:Int) :
    atomRel W a b b c = W b * W 0 * atom W a c := by
  unfold atomRel
  rw [sub_self,zero_add,atomSame,mul_comm (atom W a c)]

theorem atomRelSame34 {R:Type u} [CommRing R] (W:Int→R) (a b c:Int) :
    atomRel W a b c c = W c * W 0 * atom W a b := by
  unfold atomRel
  rw [sub_add_cancel,atomSame,mul_comm (atom W a b)]
#print axioms atomRelSame12
#print axioms atomRelSame23
#print axioms atomRelSame34
#print axioms intDouble
#print axioms intSelfSub
#print axioms atomSame
#print axioms halfTwice
#print axioms twiceIntHalf
end Peanlib.EDSPilot
