import IntCastArithmeticPort
import Mathlib.Algebra.Ring.Periodic
namespace Peanlib.CloudPeriodic
open Peanlib.CloudNatCastMapPrime Peanlib.CloudIntCastArithmetic
universe u v
variable {A:Type u} {B:Type v} {f:A→B} {c x:A}
set_option maxHeartbeats 0
private def Per [Add A] (f:A→B) (c:A) : Prop := ∀ x:A,f (x+c)=f x
private def Anti [Add A] [Neg B] (f:A→B) (c:A) : Prop := ∀ x:A,f (x+c)= -(f x)

theorem natPeriod [AddMonoid A] (h:Per f c) (n:Nat) : Per f (n•c) := by
  refine propagate (fun k=>Per f (k•c)) ?_ ?_ n
  · intro x;rw [zero_nsmul,add_zero]
  · intro k ih x
    rw [succ_nsmul,←add_assoc,h,ih]

private theorem scalarAdd [AddMonoid A] (a:A) (m n:Nat) : (m+n)•a=m•a+n•a := by
  refine propagate (fun k=>(m+k)•a=m•a+k•a) ?_ ?_ n
  · rw [Nat.add_zero,zero_nsmul,add_zero]
  · intro k ih;rw [Nat.add_succ,succ_nsmul,succ_nsmul,ih,add_assoc]

private theorem scalarMulNat [NonAssocSemiring A] (n:Nat) (a:A) : n•a=(n:A)*a := by
  refine propagate (fun k=>k•a=(k:A)*a) ?_ ?_ n
  · rw [zero_nsmul,Nat.cast_zero,zero_mul]
  · intro k ih;rw [succ_nsmul,ih,Nat.cast_succ,add_mul,one_mul]
theorem natMulPeriod [NonAssocSemiring A] (h:Per f c) (n:Nat) : Per f ((n:A)*c) :=
  scalarMulNat n c ▸ natPeriod h n

section Group
variable [g:AddGroup A]
local instance (priority:=3000) cleanZero : Zero A := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
local instance (priority:=3000) cleanNeg : Neg A := g.toSubNegMonoid.toNeg
local instance (priority:=3000) cleanSub : Sub A := g.toSubNegMonoid.toSub
local instance (priority:=3000) cleanZsmul : ZSMul A := g.toSubNegMonoid.toZSMul
private theorem negPeriod (h:Per f c) : Per f (-c) := by
  intro a
  have q:=h (a+(-c))
  rw [add_assoc,g.neg_add_cancel,add_zero] at q
  exact q.symm
theorem negNatPeriod (h:Per f c) (n:Nat) : Per f (-(n•c)) := negPeriod (natPeriod h n)
theorem subNatScalar (h:Per f c) (n:Nat) : f (x-n•c)=f x := by
  rw [g.toSubNegMonoid.sub_eq_add_neg]
  exact negNatPeriod h n x
private theorem zNatScalar (a:A) (n:Nat) : (n:Int)•a=n•a := by
  refine propagate (fun k=>(k:Int)•a=k•a) ?_ ?_ n
  · exact (g.toSubNegMonoid.zsmul_zero' a).trans (zero_nsmul a).symm
  · intro k ih;exact (g.toSubNegMonoid.zsmul_succ' k a).trans ((congrArg (fun t=>t+a) ih).trans (succ_nsmul a k).symm)
private theorem zNegScalar (a:A) (n:Nat) : Int.negSucc n•a=-(n.succ•a) :=
  (g.toSubNegMonoid.zsmul_neg' n a).trans (congrArg Neg.neg (zNatScalar a n.succ))
theorem intPeriod (h:Per f c) (n:Int) : Per f (n•c) := by
  cases n with
  | ofNat k=>change Per f ((k:Int)•c);rw [zNatScalar];exact natPeriod h k
  | negSucc k=>rw [zNegScalar];exact negNatPeriod h k.succ
theorem subIntScalar (h:Per f c) (n:Int) : f (x-n•c)=f x := by
  rw [g.toSubNegMonoid.sub_eq_add_neg]
  exact negPeriod (intPeriod (c:=c) h n) x
theorem intScalarEq (h:Per f c) (n:Int) : f (n•c)=f 0 := by
  have q:=intPeriod h n 0
  rw [zero_add] at q
  exact q
end Group

section SubComm
variable [s:SubtractionCommMonoid A]
local instance (priority:=3000) subCommNeg : Neg A := s.toSubtractionMonoid.toSubNegMonoid.toNeg
local instance (priority:=3000) subCommSub : Sub A := s.toSubtractionMonoid.toSubNegMonoid.toSub
theorem natScalarSub (h:Per f c) (n:Nat) : f (n•c-x)=f (-x) := by
  rw [s.toSubtractionMonoid.toSubNegMonoid.sub_eq_add_neg,add_comm]
  exact natPeriod h n (-x)
end SubComm

section AddComm
variable [s:AddCommGroup A]
local instance (priority:=3000) addCommNeg : Neg A := s.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=3000) addCommSub : Sub A := s.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) addCommZsmul : ZSMul A := s.toAddGroup.toSubNegMonoid.toZSMul
theorem intScalarSub (h:Per f c) (n:Int) : f (n•c-x)=f (-x) := by
  rw [s.toAddGroup.toSubNegMonoid.sub_eq_add_neg,add_comm]
  exact intPeriod h n (-x)
end AddComm

theorem natScalarEq [AddMonoid A] (h:Per f c) (n:Nat) : f (n•c)=f 0 := by
  have q:=natPeriod h n 0
  rw [zero_add] at q
  exact q
theorem natMulEq [NonAssocSemiring A] (h:Per f c) (n:Nat) : f ((n:A)*c)=f 0 := by
  rw [← scalarMulNat]
  exact natScalarEq h n

section Ring
variable [r:NonAssocRing A]
local instance (priority:=3000) ringNeg : Neg A := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=3000) ringSub : Sub A := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toSub
theorem negNatMulPeriod (h:Per f c) (n:Nat) : Per f (-((n:A)*c)) := by
  rw [← scalarMulNat];exact negNatPeriod h n
theorem subNatMul (h:Per f c) (n:Nat) : f (x-(n:A)*c)=f x := by
  rw [←scalarMulNat];exact subNatScalar h n
theorem natMulSub (h:Per f c) (n:Nat) : f ((n:A)*c-x)=f (-x) := by
  rw [←scalarMulNat];exact natScalarSub h n
private theorem scalarMulInt (n:Int) (a:A) : n•a=(n:A)*a := by
  cases n with
  | ofNat k=>
    change (k:Int)•a=((Int.ofNat k:Int):A)*a
    rw [zNatScalar,ofNatCF,scalarMulNat]
  | negSucc k=>rw [zNegScalar,negSuccCF,neg_mul,scalarMulNat]
theorem intMulPeriod (h:Per f c) (n:Int) : Per f ((n:A)*c) := by
  rw [←scalarMulInt];exact intPeriod h n
theorem subIntMul (h:Per f c) (n:Int) : f (x-(n:A)*c)=f x := by
  rw [←scalarMulInt];exact subIntScalar h n
theorem intMulSub (h:Per f c) (n:Int) : f ((n:A)*c-x)=f (-x) := by
  rw [←scalarMulInt];exact intScalarSub h n
theorem intMulEq (h:Per f c) (n:Int) : f ((n:A)*c)=f 0 := by
  rw [←scalarMulInt];exact intScalarEq h n
end Ring

section Anti
variable [AddMonoid A] [i:InvolutiveNeg B]
private theorem doublePeriod (h:Anti f c) : Per f (2•c) := by
  intro x
  rw [show (2:Nat)=1+1 by rfl,scalarAdd,one_nsmul,←add_assoc,h,h,i.neg_neg]
theorem evenNatPeriod (h:Anti f c) (n:Nat) : Per f ((2*n)•c) := by
  refine propagate (fun k=>Per f ((2*k)•c)) ?_ ?_ n
  · intro x;rw [Nat.mul_zero,zero_nsmul,add_zero]
  · intro k ih x
    rw [Nat.mul_succ,scalarAdd,←add_assoc,doublePeriod h,ih]
theorem oddNatAnti (h:Anti f c) (n:Nat) : Anti f ((2*n+1)•c) := by
  intro x
  rw [scalarAdd,one_nsmul,←add_assoc,h,evenNatPeriod h n]
end Anti
section AntiGroup
variable [g:AddGroup A] [i:InvolutiveNeg B]
local instance (priority:=3000) aNeg : Neg A := g.toSubNegMonoid.toNeg
local instance (priority:=3000) aZSMul : ZSMul A := g.toSubNegMonoid.toZSMul
private theorem antiNeg (h:Anti f c) : Anti f (-c) := by
  intro x
  have q:=h (x+(-c))
  rw [add_assoc,g.neg_add_cancel,add_zero] at q
  have q' := congrArg Neg.neg q
  rw [i.neg_neg] at q'
  exact q'.symm
theorem evenIntPeriod (h:Anti f c) (n:Int) : Per f ((2*n)•c) := by
  cases n with
  | ofNat k=>
    change Per f (((2*k:Nat):Int)•c)
    rw [zNatScalar c (2*k)]
    exact evenNatPeriod h k
  | negSucc k=>
    change Per f ((Int.negSucc (2*k+1))•c)
    rw [zNegScalar c (2*k+1)]
    exact negPeriod (evenNatPeriod h k.succ)
theorem oddIntAnti (h:Anti f c) (n:Int) : Anti f ((2*n+1)•c) := by
  cases n with
  | ofNat k=>
    change Anti f (((2*k+1:Nat):Int)•c)
    rw [zNatScalar c (2*k+1)]
    exact oddNatAnti h k
  | negSucc k=>
    change Anti f (Int.negSucc (2*k)•c)
    rw [zNegScalar c (2*k)]
    exact antiNeg (oddNatAnti h k)
end AntiGroup

section AntiSemiring
variable [NonAssocSemiring A] [InvolutiveNeg B]
theorem evenNatMul (h:Anti f c) (n:Nat) : Per f ((n:A)*(((2:Nat):A)*c)) := by
  have q:=natPeriod (doublePeriod h) n
  rw [scalarMulNat 2 c,scalarMulNat n (((2:Nat):A)*c)] at q
  exact q
theorem oddNatMul (h:Anti f c) (n:Nat) : Anti f ((n:A)*(((2:Nat):A)*c)+c) := by
  intro x
  rw [←add_assoc,h,evenNatMul h n]
end AntiSemiring
section AntiRing
variable [NonAssocRing A] [InvolutiveNeg B]
theorem evenIntMul (h:Anti f c) (n:Int) : Per f ((n:A)*(((2:Nat):A)*c)) := by
  have q:=intPeriod (doublePeriod h) n
  rw [scalarMulNat 2 c,scalarMulInt n (((2:Nat):A)*c)] at q
  exact q
theorem oddIntMul (h:Anti f c) (n:Int) : Anti f ((n:A)*(((2:Nat):A)*c)+c) := by
  intro x
  rw [←add_assoc,h,evenIntMul h n]
end AntiRing
private theorem antiZeroNat [NonAssocSemiring A] [Zero B] [Neg B] (h:Anti f c)
    (hz:-(0:B)=0) (hi:f 0=0) (n:Nat) : f ((n:A)*c)=0 := by
  refine propagate (fun k=>f ((k:A)*c)=0) ?_ ?_ n
  · rw [Nat.cast_zero,zero_mul,hi]
  · intro k ih;rw [Nat.cast_succ,add_mul,one_mul,h,ih,hz]
theorem antiNatMulZero [NonAssocSemiring A] [NegZeroClass B] (h:Anti f c) (hi:f 0=0) :
    ∀ n:Nat,f ((n:A)*c)=0 := fun n=>antiZeroNat h NegZeroClass.neg_zero hi n
section AntiZeroRing
variable [r:NonAssocRing A] [s:SubtractionMonoid B]
local instance (priority:=3000) betaNeg : Neg B := s.toSubNegMonoid.toNeg
local instance (priority:=3000) betaZero : Zero B := s.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
local instance (priority:=3000) betaInvNeg : InvolutiveNeg B := s.toInvolutiveNeg
local instance (priority:=3000) aRingNeg : Neg A := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
theorem antiIntMulZero (h:Anti f c) (hi:f 0=0) : ∀ n:Int,f ((n:A)*c)=0 := by
  have hz:-(0:B)=0 := s.neg_eq_of_add 0 0 (zero_add 0)
  intro n;cases n with
  | ofNat k=>rw [ofNatCF];exact antiZeroNat h hz hi k
  | negSucc k=>
    rw [negSuccCF,neg_mul,←mul_neg]
    exact antiZeroNat (antiNeg h) hz hi k.succ
end AntiZeroRing
end Peanlib.CloudPeriodic
