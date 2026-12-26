import GaussianEuclidCoordinate
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.GaussianUnitSupport
open Peanlib.GaussianNorm Peanlib.GaussianNormMul Peanlib.GaussianEuclidCoordinate Peanlib.IntXgcd Peanlib.ZModInt Peanlib.SignedDiv Peanlib.IntFibRecPort Peanlib.SignedBits
theorem gExt {a b:G} (hr:a.re=b.re) (hi:a.im=b.im) : a=b := by
  cases a
  cases b
  exact congrArg₂ Zsqrtd.mk hr hi
theorem mulSub (a b c:Int) : a*(b-c)=a*b-a*c :=
  (intMulCommXCF a (b-c)).trans ((subMul b c a).trans (congrArg₂ Int.sub (intMulCommXCF b a) (intMulCommXCF c a)))
theorem reArrange (a b c d:Int) : (a-b)-(c+d)=(a-c)-(d+b) := by
  change (a+(-b))+(-(c+d))=(a+(-c))+(-(d+b))
  rw [negAdd,negAdd,intAddAddCommClean,intAddCommCF (-b) (-d)]
theorem imArrange (a b c d:Int) : (a-b)+(c+d)=(a+c)+(d-b) := by
  change (a+(-b))+(c+d)=(a+c)+(d+(-b))
  rw [intAddAddCommClean,intAddCommCF (-b) d]
theorem gMulAssoc (x y z:G) : (x*y)*z=x*(y*z) := by
  apply gExt
  · rw [reFormula,reFormula,imFormula,reFormula,reFormula,imFormula]
    rw [subMul,intAddMulCF,mulSub,intMulAddClean]
    rw [intMulAssocCF,intMulAssocCF,intMulAssocCF,intMulAssocCF]
    exact reArrange _ _ _ _
  · rw [imFormula,reFormula,imFormula,imFormula,imFormula,reFormula]
    rw [subMul,intAddMulCF,intMulAddClean,mulSub]
    rw [intMulAssocCF,intMulAssocCF,intMulAssocCF,intMulAssocCF]
    exact imArrange _ _ _ _
theorem intZeroMul (a:Int) : 0*a=0 := by
  cases a with
  | ofNat n=>exact congrArg Int.ofNat (Nat.zero_mul n)
  | negSucc n=>exact congrArg Int.negOfNat (Nat.zero_mul n.succ)
theorem gOneMul (x:G) : (1:G)*x=x := by
  apply gExt
  · rw [reFormula]
    change (1:Int)*x.re-0*x.im=x.re
    rw [intMulCommXCF 1 x.re,intMulOneCF,intZeroMul,Int.sub_eq_add_neg]
    exact Peanlib.SignedDiv.addZeroCF _
  · rw [imFormula]
    change (1:Int)*x.im+0*x.re=x.im
    rw [intMulCommXCF 1 x.im,intMulOneCF,intZeroMul]
    exact Peanlib.SignedDiv.addZeroCF _
theorem gMulOne (x:G) : x*(1:G)=x := by
  apply gExt
  · rw [reFormula]
    change x.re*1-x.im*0=x.re
    rw [intMulOneCF,Int.mul_zero,Int.sub_eq_add_neg]
    exact Peanlib.SignedDiv.addZeroCF _
  · rw [imFormula]
    change x.re*0+x.im*1=x.im
    rw [Int.mul_zero,intMulOneCF]
    exact zeroAdd _
@[instance_reducible] def gMonoid : Monoid G where
  mul := fun a b=>a*b
  one := 1
  mul_assoc := gMulAssoc
  one_mul := gOneMul
  mul_one := gMulOne
  npow := fun n a => npowRec n a
  npow_zero := fun _=>rfl
  npow_succ := fun _ _=>rfl
abbrev gUnit (x:G) := @IsUnit G gMonoid x
abbrev gIrred (x:G) := @Irreducible G gMonoid x
@[instance_reducible] def rawMonoid : Monoid G := GaussianInt.instCommRing.toMonoid
def rawIrred (x:G) : Prop := @Irreducible G rawMonoid x
def gnat (p:Nat) : G := ⟨Int.ofNat p,0⟩
theorem gOneNorm : (1:G).norm.natAbs=1 := rfl
theorem gUnitNorm {x:G} : gUnit x↔x.norm.natAbs=1 := by
  constructor
  · rintro ⟨u,rfl⟩
    have eqn : u.val.norm.natAbs*u.inv.norm.natAbs=1 :=
      (normProduct u.val u.inv).symm.trans (congrArg (fun x:G=>x.norm.natAbs) u.val_inv)
    let a:=u.val.norm.natAbs
    let b:=u.inv.norm.natAbs
    have az : a≠0 := fun e=>Nat.noConfusion (((congrArg (·*b) e).trans (Nat.zero_mul b)).symm.trans eqn)
    have bz : b≠0 := fun e=>Nat.noConfusion (((congrArg (a*·) e).trans (Nat.mul_zero a)).symm.trans eqn)
    have le0 : a*1≤a*b := Nat.mul_le_mul_left a (Nat.pos_of_ne_zero bz)
    have le1 : a≤a*b := Eq.mp (congrArg (fun n:Nat=>n≤a*b) (Nat.mul_one a)) le0
    have le : a≤1 := Eq.mp (congrArg (fun n:Nat=>a≤n) eqn) le1
    exact Nat.le_antisymm le (Nat.pos_of_ne_zero az)
  · intro h
    have he : x.norm=1 := (normOfNat x).trans (congrArg Int.ofNat ((normMagnitude x).symm.trans h))
    have e1 : x*star x=1 := by
      apply gExt
      · rw [reFormula]
        change x.re*x.re-x.im*(-x.im)=1
        rw [mulNegRight,Int.sub_eq_add_neg,Int.neg_neg,←normAsSum,he]
      · rw [imFormula]
        change x.re*(-x.im)+x.im*x.re=0
        rw [mulNegRight,intMulCommXCF x.im x.re,intAddCommCF]
        exact addNegSelf _
    have e2 : star x*x=1 := by
      apply gExt
      · rw [reFormula]
        change x.re*x.re-(-x.im)*x.im=1
        rw [intNegMulXCF,Int.sub_eq_add_neg,Int.neg_neg,←normAsSum,he]
      · rw [imFormula]
        change x.re*x.im+(-x.im)*x.re=0
        rw [intNegMulXCF,intMulCommXCF x.im x.re]
        exact addNegSelf _
    exact ⟨⟨x,star x,e1,e2⟩,rfl⟩
end Peanlib.GaussianUnitSupport
#print axioms Peanlib.GaussianUnitSupport.gMulAssoc
#print axioms Peanlib.GaussianUnitSupport.gOneMul
#print axioms Peanlib.GaussianUnitSupport.gMulOne
#print axioms Peanlib.GaussianUnitSupport.gMonoid
#print axioms Peanlib.GaussianUnitSupport.gUnitNorm
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let a := mkConst `Peanlib.GaussianUnitSupport.gMonoid
  let b := mkConst `Peanlib.GaussianUnitSupport.rawMonoid
  let .ok true := Kernel.isDefEq env {} a b | throwError "raw monoid not definitionally equal"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.GaussianUnitSupport.rawIrred) (mkConst `Peanlib.GaussianUnitSupport.gIrred) | throwError "raw irreducibility not definitionally equal"
  logInfo "whole raw Gaussian monoid and irreducibility kernel defeq true"
