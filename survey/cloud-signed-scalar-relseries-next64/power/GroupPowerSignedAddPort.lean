import GroupPowerBasicDraft
import IntCastArithmeticPort
namespace Peanlib.CloudGroupPowerSignedAdd
open Peanlib.CloudGroupPower Peanlib.CloudGroupPowerBasic Peanlib.CloudIntCastArithmetic
open Peanlib.CloudNatCastMapPrime
universe u
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

section Group
variable {G : Type u} [g : Group G]
local instance cleanDivInv : DivInvMonoid G := g.toDivInvMonoid
local instance cleanMonoid : Monoid G := g.toDivInvMonoid.toMonoid
local instance cleanMulOne : MulOneClass G := g.toDivInvMonoid.toMonoid.toMulOneClass
local instance cleanOne : One G := g.toDivInvMonoid.toMonoid.toMulOneClass.toOne
local instance cleanMul : Mul G := g.toDivInvMonoid.toMonoid.toMulOneClass.toMul
local instance cleanInv : Inv G := g.toDivInvMonoid.toInv
local instance cleanPowInt : Pow G Int := @ZPow.toPow G g.toDivInvMonoid.toZPow
local instance cleanPowNat : Pow G Nat := @NPow.toPow G g.toDivInvMonoid.toMonoid.toNPow
local instance cleanDiv : Div G := g.toDivInvMonoid.toDiv

theorem powSubNat {G : Type u} [g : Group G] (a : G) {m n : Nat} (h : n≤m) :
    a^(m-n)=a^m*(a^n)⁻¹ := by
  have e := congrArg (fun k:Nat=>a^k) (natSubAddCF h)
  rw [addPower] at e
  have e' := congrArg (fun x:G=>x*(a^n)⁻¹) e
  rw [mul_assoc,mul_inv_cancel,mul_one] at e'
  exact e'

theorem invPowSubNat {G : Type u} [g : Group G] (a : G) {m n : Nat} (h : n≤m) :
    a⁻¹^(m-n)=(a^m)⁻¹*a^n := by
  rw [powSubNat a⁻¹ h,invNatPower,invNatPower,inv_inv]

private theorem subNatPower (a : G) (m n : Nat) :
    a^(Int.subNatNat m n)=a^m*(a^n)⁻¹ := by
  unfold Int.subNatNat
  cases e : n-m with
  | zero =>
    change a^((m-n:Nat):Int)=a^m*(a^n)⁻¹
    rw [natCastZPower]
    exact powSubNat a (Nat.le_of_sub_eq_zero e)
  | succ k =>
    have h : m≤n := by
      cases Nat.lt_or_ge m n with
      | inl l => exact Nat.le_of_lt l
      | inr l => exact False.elim ((fun (hh : Nat.succ k=0)=>nomatch hh) (e.symm.trans (natSubZeroCF l)))
    rw [negSuccZPower]
    have t := powSubNat a h
    rw [e] at t
    rw [t,mul_inv_rev,inv_inv]

private theorem natPowInvComm (a : G) (m n : Nat) :
    a^m*(a^n)⁻¹=(a^n)⁻¹*a^m := by
  have e := congrArg (fun x:G=>(a^n)⁻¹*x*(a^n)⁻¹) (commutePowers a m n)
  rw [←mul_assoc (a^n)⁻¹ (a^m) (a^n),mul_inv_cancel_right,inv_mul_cancel_left] at e
  exact e.symm

private theorem castSubNat (m n : Nat) : (m:Int)-(n:Int)=Int.subNatNat m n := by
  cases n with
  | zero =>
    change Int.ofNat m = Int.subNatNat m 0
    unfold Int.subNatNat
    rw [Nat.zero_sub,Nat.sub_zero]
  | succ n => rfl

private theorem doubleSucc (m n:Nat) : m+n+1+1=(m+1)+(n+1) := by
  calc
    m+n+1+1 = (m+n).succ.succ := rfl
    _ = ((m+1)+n).succ := congrArg Nat.succ (Nat.succ_add m n).symm
    _ = (m+1)+(n+1) := (Nat.add_succ (m+1) n).symm

theorem signedAddPower (a : G) (m n : Int) : a^(m+n)=a^m*a^n := by
  cases m with
  | ofNat m =>
    cases n with
    | ofNat n =>
      change a^((m+n:Nat):Int)=a^(m:Int)*a^(n:Int)
      rw [natCastZPower,natCastZPower,natCastZPower,addPower]
    | negSucc n =>
      change a^(Int.subNatNat m n.succ)=a^(m:Int)*a^(Int.negSucc n)
      rw [subNatPower,natCastZPower,negSuccZPower]
  | negSucc m =>
    cases n with
    | ofNat n =>
      change a^(Int.subNatNat n m.succ)=a^(Int.negSucc m)*a^(n:Int)
      rw [subNatPower,negSuccZPower,natCastZPower,natPowInvComm]
    | negSucc n =>
      change a^(Int.negSucc (m+n+1))=a^(Int.negSucc m)*a^(Int.negSucc n)
      rw [negSuccZPower,negSuccZPower,negSuccZPower,doubleSucc,addPower,
        commutePowers a m.succ n.succ,mul_inv_rev]

theorem signedSubPower {G : Type u} [g : Group G] (a : G) (m n : Int) : a^(m-n)=a^m*(a^n)⁻¹ := by
  rw [Int.sub_eq_add_neg,signedAddPower,negSignedPower]

theorem signedAddOne (a : G) (n : Int) : a^(n+1)=a^n*a := by rw [signedAddPower,zpow_one]
theorem signedOneAdd (a : G) (n : Int) : a^(1+n)=a*a^n := by rw [signedAddPower,zpow_one]

private theorem intAddCommCF (m n : Int) : m+n=n+m := by
  cases m with
  | ofNat m =>
    cases n with
    | ofNat n => exact congrArg Int.ofNat (Nat.add_comm m n)
    | negSucc n => rfl
  | negSucc m =>
    cases n with
    | ofNat n => rfl
    | negSucc n => exact congrArg Int.negSucc (congrArg Nat.succ (Nat.add_comm m n))

theorem signedMulComm (a:G) (m n:Int) : a^m*a^n=a^n*a^m := by
  rw [←signedAddPower,←signedAddPower,intAddCommCF m n]

theorem mulZpowSelf (a:G) (n:Int) : a^n*a=a^(n+1) := (signedAddOne a n).symm

theorem mulSelfZpow (a:G) (n:Int) : a*a^n=a^(n+1) := by
  calc
    a*a^n = a^(1+n) := (signedOneAdd a n).symm
    _ = a^(n+1) := congrArg (fun k:Int=>a^k) (intAddCommCF 1 n)

theorem signedSubOne {G : Type u} [g : Group G] (a:G) (n:Int) : a^(n-1)=a^n*a⁻¹ := by rw [signedSubPower,zpow_one]

theorem castSubPower (a:G) (m n:Nat) : a^((m: Int)-(n:Int))=a^m/a^n := by
  rw [castSubNat,subNatPower,g.toDivInvMonoid.div_eq_mul_inv]

theorem castSubOne (a:G) (n:Nat) : a^((n:Int)-1)=a^n/a := by
  rw [signedSubPower,natCastZPower,zpow_one,g.toDivInvMonoid.div_eq_mul_inv]

theorem oneSubCast (a:G) (n:Nat) : a^(1-(n:Int))=a/a^n := by
  rw [signedSubPower,natCastZPower,zpow_one,g.toDivInvMonoid.div_eq_mul_inv]

end Group
end Peanlib.CloudGroupPowerSignedAdd
