import QuadraticHost
namespace Peanlib.QuadraticUnits
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem mulAssoc (p:Nat) (hp:0<p) (a b c:ZMod p) : zmul p (zmul p a b) c=zmul p a (zmul p b c) := by
  calc
    _=zmul p (zcast p (a.val*b.val)) (zcast p c.val):=(congrArg (fun z=>zmul p z c) (mulVals p hp a b).symm).trans (congrArg (zmul p (zcast p (a.val*b.val))) (viaVal p hp c).symm)
    _=zcast p ((a.val*b.val)*c.val):=(zcastProduct p _ _ hp).symm
    _=zcast p (a.val*(b.val*c.val)):=congrArg (zcast p) (Peanlib.Compare.mulAssoc _ _ _)
    _=zmul p (zcast p a.val) (zcast p (b.val*c.val)):=zcastProduct p _ _ hp
    _=_:=(congrArg (fun z=>zmul p z (zcast p (b.val*c.val))) (viaVal p hp a)).trans (congrArg (zmul p a) (mulVals p hp b c))
theorem mulComm (p:Nat) (hp:0<p) (a b:ZMod p) : zmul p a b=zmul p b a :=
  (mulVals p hp a b).symm.trans ((congrArg (zcast p) (Nat.mul_comm _ _)).trans (mulVals p hp b a))
theorem mulOne (p:Nat) (hp:0<p) (a:ZMod p) : zmul p a (zone p)=a := by
  calc
    _=zmul p (zcast p a.val) (zcast p 1):=(congrArg (fun z=>zmul p z (zone p)) (viaVal p hp a).symm).trans (congrArg (zmul p (zcast p a.val)) (zcastOne p).symm)
    _=zcast p (a.val*1):=(zcastProduct p _ _ hp).symm
    _=zcast p a.val:=congrArg (zcast p) (Nat.mul_one _)
    _=a:=viaVal p hp a
theorem oneMul (p:Nat) (hp:0<p) (a:ZMod p) : zmul p (zone p) a=a := (mulComm p hp _ _).trans (mulOne p hp a)
theorem powZero (p:Nat) (hp:0<p) (a:ZMod p) : zpow p 0 a=zone p := by cases p with | zero => exact False.elim (Nat.not_lt_zero _ hp) | succ p => rfl
theorem powSucc (p:Nat) (hp:0<p) (n:Nat) (a:ZMod p) : zpow p (n+1) a=zmul p (zpow p n a) a := by cases p with | zero => exact False.elim (Nat.not_lt_zero _ hp) | succ p => rfl
private theorem positive (p:Nat) (hp:factorPrime p) : 0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp)
@[instance_reducible] def zMonoid (p:Nat) (hp:factorPrime p) : Monoid (ZMod p) where
  mul:=zmul p
  mul_assoc:=mulAssoc p (positive p hp)
  one:=zone p
  one_mul:=oneMul p (positive p hp)
  mul_one:=mulOne p (positive p hp)
  npow:=zpow p
  npow_zero:=powZero p (positive p hp)
  npow_succ:=powSucc p (positive p hp)
abbrev zunits (p:Nat) (hp:factorPrime p) := @Units (ZMod p) (zMonoid p hp)
def zunitOne (p:Nat) (hp:factorPrime p) : zunits p hp := @One.one (zunits p hp) (@Units.instOne (ZMod p) (zMonoid p hp))
private theorem zpowOnes (p:Nat) (hp:0<p) (n:Nat) : zpow p n (zone p)=zone p := by
  induction n with
  | zero => exact powZero p hp _
  | succ n ih => rw [powSucc p hp,ih,mulOne p hp]
private theorem zmulCross (p:Nat) (hp:0<p) (a b c d:ZMod p) : zmul p (zmul p a b) (zmul p c d)=zmul p (zmul p a c) (zmul p b d) := by
  calc
    _=zmul p a (zmul p b (zmul p c d)):=mulAssoc p hp _ _ _
    _=zmul p a (zmul p (zmul p b c) d):=congrArg (zmul p a) (mulAssoc p hp _ _ _).symm
    _=zmul p a (zmul p (zmul p c b) d):=congrArg (fun x=>zmul p a (zmul p x d)) (mulComm p hp _ _)
    _=zmul p a (zmul p c (zmul p b d)):=congrArg (zmul p a) (mulAssoc p hp _ _ _)
    _=_:=(mulAssoc p hp _ _ _).symm
private theorem zpowMulDist (p:Nat) (hp:0<p) (n:Nat) (a b:ZMod p) : zpow p n (zmul p a b)=zmul p (zpow p n a) (zpow p n b) := by
  induction n with
  | zero => rw [powZero p hp,powZero p hp,powZero p hp,mulOne p hp]
  | succ n ih => rw [powSucc p hp,powSucc p hp,powSucc p hp,ih,zmulCross p hp]
def zunitPow (p:Nat) (hp:factorPrime p) (n:Nat) (a:zunits p hp) : zunits p hp where
  val:=zpow p n a.val
  inv:=zpow p n a.inv
  val_inv := (zpowMulDist p (positive p hp) n a.val a.inv).symm.trans ((congrArg (zpow p n) a.val_inv).trans (zpowOnes p (positive p hp) n))
  inv_val := (zpowMulDist p (positive p hp) n a.inv a.val).symm.trans ((congrArg (zpow p n) a.inv_val).trans (zpowOnes p (positive p hp) n))
theorem powTwo (p:Nat) (hp:0<p) (a:ZMod p) : zpow p 2 a=zmul p a a := by
  change zpow p ((0+1)+1) a=zmul p a a
  rw [powSucc p hp,powSucc p hp,powZero p hp,oneMul p hp]
theorem mulZero (p:Nat) (hp:0<p) (a:ZMod p) : zmul p a (zzero p)=zzero p := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p => apply Fin.ext;change (a.val*0)%p.succ=0;rw [Nat.mul_zero];exact (dvdMod _ _).mp (dvdToZero _)
private theorem zoneNeZero (p:Nat) (hp:factorPrime p) : zone p≠zzero p := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ (positive _ hp))
  | succ p =>
    intro h
    have e:1%p.succ=0:=congrArg Fin.val h
    exact Nat.noConfusion ((smallMod (positive _ hp) (factorPrimeLower _ hp)).symm.trans e)
theorem unitNonzero (p:Nat) (hp:factorPrime p) (a:zunits p hp) : a.val≠zzero p := by
  intro h
  have eq:=a.inv_val
  change zmul p a.inv a.val=zone p at eq
  rw [h,mulZero p (positive p hp)] at eq
  exact zoneNeZero p hp eq.symm
theorem unitSquareFrom (p:Nat) (hp:factorPrime p) (a:zunits p hp) (h:cleanSquare p a.val) : ∃ b:zunits p hp,zunitPow p hp 2 b=a := by
  obtain ⟨r,e⟩:=h
  have pos:=positive p hp
  have invEq : zmul p r (zmul p r a.inv)=zone p := (mulAssoc p pos _ _ _).symm.trans ((congrArg (fun z=>zmul p z a.inv) e.symm).trans a.val_inv)
  let b:zunits p hp := ⟨r,zmul p r a.inv,invEq,(mulComm p pos _ _).trans invEq⟩
  refine ⟨b,Units.ext ?_⟩
  change zpow p 2 r=a.val
  exact (powTwo p pos r).trans e.symm
end Peanlib.QuadraticUnits
#print axioms Peanlib.QuadraticUnits.zMonoid
#print axioms Peanlib.QuadraticUnits.zunitPow
#print axioms Peanlib.QuadraticUnits.unitNonzero
#print axioms Peanlib.QuadraticUnits.unitSquareFrom
