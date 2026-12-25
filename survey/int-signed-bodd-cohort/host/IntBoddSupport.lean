import IntBitSupport
namespace Peanlib.SignedBits
open Peanlib.SignedDiv Peanlib.SignedEncoding Peanlib.SignedCongr
theorem digitCongrCF (H:NatParityCert) (x:Int) :
    Int.ModEq 2 x (Int.ofNat (ibodd x).toNat) := by
  rw [signedBoddRemCF H]
  exact intCongrOfDecomp x 2 (x/2) (x%2) (edivDecompose x 2)

theorem parityCongrCF (H:NatParityCert) {x y:Int} (h:Int.ModEq 2 x y) : ibodd x=ibodd y :=
  boolFromNatCF (Int.ofNat.inj ((signedBoddRemCF H x).trans ((show x%2=y%2 from h).trans (signedBoddRemCF H y).symm)))

theorem digitAddCF (a b:Bool) : ibodd (Int.ofNat a.toNat+Int.ofNat b.toNat)=xor a b := by
  cases a <;> cases b <;> rfl
theorem digitSubCF (a b:Bool) : ibodd (Int.ofNat a.toNat-Int.ofNat b.toNat)=xor a b := by
  cases a <;> cases b <;> rfl
theorem digitMulCF (a b:Bool) : ibodd (Int.ofNat a.toNat*Int.ofNat b.toNat)=(a && b) := by
  cases a <;> cases b <;> rfl
theorem digitNegCF (a:Bool) : ibodd (-Int.ofNat a.toNat)=a := by cases a <;> rfl

theorem parityAddCF (H:NatParityCert)
    (F:∀ m a b c d:Int, Int.ModEq m a b → Int.ModEq m c d → Int.ModEq m (a+c) (b+d)) (x y:Int) :
    ibodd (x+y)=xor (ibodd x) (ibodd y) :=
  (parityCongrCF H (F 2 x _ y _ (digitCongrCF H x) (digitCongrCF H y))).trans (digitAddCF _ _)
theorem paritySubCF (H:NatParityCert)
    (F:∀ m a b c d:Int, Int.ModEq m a b → Int.ModEq m c d → Int.ModEq m (a-c) (b-d)) (x y:Int) :
    ibodd (x-y)=xor (ibodd x) (ibodd y) :=
  (parityCongrCF H (F 2 x _ y _ (digitCongrCF H x) (digitCongrCF H y))).trans (digitSubCF _ _)
theorem parityMulCF (H:NatParityCert)
    (F:∀ m a b c d:Int, Int.ModEq m a b → Int.ModEq m c d → Int.ModEq m (a*c) (b*d)) (x y:Int) :
    ibodd (x*y)=(ibodd x && ibodd y) :=
  (parityCongrCF H (F 2 x _ y _ (digitCongrCF H x) (digitCongrCF H y))).trans (digitMulCF _ _)
theorem parityNegCF (H:NatParityCert)
    (F:∀ m a b:Int, Int.ModEq m a b → Int.ModEq m (-a) (-b)) (x:Int) :
    ibodd (-x)=ibodd x :=
  (parityCongrCF H (F 2 x _ (digitCongrCF H x))).trans (digitNegCF _)

theorem subNatNatCF (a b:Nat) : Int.subNatNat a b=Int.ofNat a-Int.ofNat b := by
  cases b with
  | zero =>
    change Int.subNatNat a 0=Int.ofNat a+0
    rw [addZeroCF]
    exact Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)
  | succ b => rfl
theorem negOfNatCF (a:Nat) : Int.negOfNat a=-(a:Int) := by cases a <;> rfl
end Peanlib.SignedBits
#print axioms Peanlib.SignedBits.digitCongrCF
#print axioms Peanlib.SignedBits.parityCongrCF
#print axioms Peanlib.SignedBits.digitAddCF
#print axioms Peanlib.SignedBits.digitSubCF
#print axioms Peanlib.SignedBits.digitMulCF
#print axioms Peanlib.SignedBits.digitNegCF
#print axioms Peanlib.SignedBits.parityAddCF
#print axioms Peanlib.SignedBits.paritySubCF
#print axioms Peanlib.SignedBits.parityMulCF
#print axioms Peanlib.SignedBits.parityNegCF
#print axioms Peanlib.SignedBits.subNatNatCF
#print axioms Peanlib.SignedBits.negOfNatCF
