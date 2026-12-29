import GroupPowerFiniteTail
namespace Peanlib.CloudGroupPowerAdditiveDual
open Peanlib.CloudGroupPowerBasic Peanlib.CloudGroupPowerSignedAdd
universe u
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false

-- Explicit operation-preserving native type tag; no hidden extensionality.
def cleanTagMonoid {G : Type u} [AddMonoid G] : Monoid (Multiplicative G) where
  mul a b := (show G from a)+(show G from b)
  one := (0:G)
  mul_assoc := fun a b c => add_assoc (show G from a) (show G from b) (show G from c)
  one_mul := fun a => zero_add (show G from a)
  mul_one := fun a => add_zero (show G from a)
  npow n a := n • (show G from a)
  npow_zero := fun a => zero_nsmul (show G from a)
  npow_succ := fun n a => succ_nsmul (show G from a) n

def cleanTagDivInv {G : Type u} [s : SubNegMonoid G] : DivInvMonoid (Multiplicative G) where
  __ := cleanTagMonoid
  inv a := -(show G from a)
  div a b := (show G from a)-(show G from b)
  div_eq_mul_inv := fun a b => s.sub_eq_add_neg (show G from a) (show G from b)
  zpow n a := n • (show G from a)
  zpow_zero' := fun a => s.zsmul_zero' (show G from a)
  zpow_succ' := fun n a => s.zsmul_succ' n (show G from a)
  zpow_neg' := fun n a => s.zsmul_neg' n (show G from a)

def cleanTagDivision {G : Type u} [s : SubtractionMonoid G] : DivisionMonoid (Multiplicative G) where
  __ := cleanTagDivInv
  inv_inv := fun a => s.toInvolutiveNeg.neg_neg (show G from a)
  mul_inv_rev := fun a b => s.neg_add_rev (show G from a) (show G from b)
  inv_eq_of_mul := fun a b h => s.neg_eq_of_add (show G from a) (show G from b) h

def cleanTagGroup {G : Type u} [g : AddGroup G] : Group (Multiplicative G) where
  __ := cleanTagDivInv
  inv_mul_cancel := fun a => neg_add_cancel (show G from a)

def cleanTagCommDivision {G : Type u} [s : SubtractionCommMonoid G] : DivisionCommMonoid (Multiplicative G) where
  __ := cleanTagDivision
  mul_comm := fun a b => add_comm (show G from a) (show G from b)

section SubtractionMonoid
variable {G : Type u} [s : SubtractionMonoid G]
local instance cleanSubNeg : SubNegMonoid G := s.toSubNegMonoid
local instance cleanNeg : Neg G := s.toSubNegMonoid.toNeg

theorem negZScalar {G : Type u} [s : SubtractionMonoid G] (a:G) (n:Int) : (-n) • a= -(n • a) := by
  letI : DivisionMonoid (Multiplicative G) := cleanTagDivision
  exact negSignedPower (G:=Multiplicative G) (a:Multiplicative G) n

theorem zScalarNeg {G : Type u} [s : SubtractionMonoid G] (a:G) (n:Int) : n • (-a)= -(n • a) := by
  letI : DivisionMonoid (Multiplicative G) := cleanTagDivision
  exact inverseSignedPower (G:=Multiplicative G) (a:Multiplicative G) n

theorem nScalarNeg {G : Type u} [s : SubtractionMonoid G] (a:G) (n:Nat) : n • (-a)= -(n • a) := by
  letI : DivisionMonoid (Multiplicative G) := cleanTagDivision
  exact invNatPower (G:=Multiplicative G) (a:Multiplicative G) n

theorem zScalarMul (a:G) (m n:Int) : (m*n) • a=n • (m • a) := by
  letI : DivisionMonoid (Multiplicative G) := cleanTagDivision
  exact signedMulPower (G:=Multiplicative G) (a:Multiplicative G) m n

theorem zScalarMulRev (a:G) (m n:Int) : (m*n) • a=m • (n • a) := by
  letI : DivisionMonoid (Multiplicative G) := cleanTagDivision
  exact signedMulPowerRev (G:=Multiplicative G) (a:Multiplicative G) m n

theorem zScalarComm (a:G) (m n:Int) : n • (m • a)=m • (n • a) := by
  letI : DivisionMonoid (Multiplicative G) := cleanTagDivision
  exact signedPowerComm (G:=Multiplicative G) (a:Multiplicative G) m n
end SubtractionMonoid

section AddGroup
variable {G : Type u} [g : AddGroup G]
local instance cleanGroupSubNeg : SubNegMonoid G := g.toSubNegMonoid
local instance cleanGroupNeg : Neg G := g.toSubNegMonoid.toNeg
local instance cleanGroupZero : Zero G := g.toAddMonoid.toZero

theorem addZScalar (a:G) (m n:Int) : (m+n) • a=m • a+n • a := by
  letI : Group (Multiplicative G) := cleanTagGroup
  exact signedAddPower (G:=Multiplicative G) (a:Multiplicative G) m n

theorem subZScalar {G : Type u} [g : AddGroup G] (a:G) (m n:Int) : (m-n) • a=m • a+ -(n • a) := by
  letI : Group (Multiplicative G) := cleanTagGroup
  exact signedSubPower (G:=Multiplicative G) (a:Multiplicative G) m n

theorem addOneZScalar (a:G) (n:Int) : (n+1) • a=n • a+a := by
  letI : Group (Multiplicative G) := cleanTagGroup
  exact signedAddOne (G:=Multiplicative G) (a:Multiplicative G) n

theorem oneAddZScalar (a:G) (n:Int) : (1+n) • a=a+n • a := by
  letI : Group (Multiplicative G) := cleanTagGroup
  exact signedOneAdd (G:=Multiplicative G) (a:Multiplicative G) n

theorem subOneZScalar {G : Type u} [g : AddGroup G] (a:G) (n:Int) : (n-1) • a=n • a+ -a := by
  letI : Group (Multiplicative G) := cleanTagGroup
  exact signedSubOne (G:=Multiplicative G) (a:Multiplicative G) n

theorem subNScalar {G : Type u} [g : AddGroup G] (a:G) {m n:Nat} (h:n≤m) : (m-n) • a=m • a+ -(n • a) := by
  letI : Group (Multiplicative G) := cleanTagGroup
  exact powSubNat (G:=Multiplicative G) (a:Multiplicative G) h

theorem subNScalarNeg {G : Type u} [g : AddGroup G] (a:G) {m n:Nat} (h:n≤m) : (m-n) • (-a)= -(m • a)+n • a := by
  letI : Group (Multiplicative G) := cleanTagGroup
  exact invPowSubNat (G:=Multiplicative G) (a:Multiplicative G) h

theorem castSubZScalar (a:G) (m n:Nat) : ((m:Int)-(n:Int)) • a=m • a-n • a := by
  letI : Group (Multiplicative G) := cleanTagGroup
  exact castSubPower (G:=Multiplicative G) (a:Multiplicative G) m n

theorem castSubOneZScalar (a:G) (n:Nat) : ((n:Int)-1) • a=n • a-a := by
  letI : Group (Multiplicative G) := cleanTagGroup
  exact castSubOne (G:=Multiplicative G) (a:Multiplicative G) n

theorem oneSubCastZScalar (a:G) (n:Nat) : (1-(n:Int)) • a=a-n • a := by
  letI : Group (Multiplicative G) := cleanTagGroup
  exact oneSubCast (G:=Multiplicative G) (a:Multiplicative G) n

theorem zScalarAddComm (a:G) (m n:Int) : m • a+n • a=n • a+m • a := by
  letI : Group (Multiplicative G) := cleanTagGroup
  exact signedMulComm (G:=Multiplicative G) (a:Multiplicative G) m n
end AddGroup

section SubtractionCommMonoid
variable {G : Type u} [s : SubtractionCommMonoid G]
local instance commSubNeg : SubNegMonoid G := s.toSubtractionMonoid.toSubNegMonoid

theorem zScalarAdd (a b:G) (n:Int) : n • (a+b)=n • a+n • b := by
  letI : DivisionCommMonoid (Multiplicative G) := cleanTagCommDivision
  exact signedProductPower (G:=Multiplicative G) (a:Multiplicative G) (b:Multiplicative G) n

theorem nScalarSub (a b:G) (n:Nat) : n • (a-b)=n • a-n • b := by
  letI : DivisionCommMonoid (Multiplicative G) := cleanTagCommDivision
  exact natQuotientPower (G:=Multiplicative G) (a:Multiplicative G) (b:Multiplicative G) n

theorem zScalarSub (a b:G) (n:Int) : n • (a-b)=n • a-n • b := by
  letI : DivisionCommMonoid (Multiplicative G) := cleanTagCommDivision
  exact signedQuotientPower (G:=Multiplicative G) (a:Multiplicative G) (b:Multiplicative G) n
end SubtractionCommMonoid
end Peanlib.CloudGroupPowerAdditiveDual
