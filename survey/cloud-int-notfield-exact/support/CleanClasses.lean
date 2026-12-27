import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.GroupWithZero.Nat
namespace Peanlib.CloudCleanNatClasses
set_option warn.classDefReducibility false
theorem addCancelCF (a b c:Nat) (h:a+b=a+c) : b=c := by
 induction a with
 | zero => simpa only [Nat.zero_add] using h
 | succ a ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.succ.inj h)
theorem mulAssocCF (a b c:Nat) : (a*b)*c=a*(b*c) := by
 induction c with
 | zero => rw [Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
 | succ c ih => rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_add,ih]
#print axioms addCancelCF
#print axioms mulAssocCF
def addCancel : AddCancelCommMonoid Nat where
 add := Nat.add
 add_assoc := Nat.add_assoc
 zero := Nat.zero
 zero_add := Nat.zero_add
 add_zero := Nat.add_zero
 add_comm := Nat.add_comm
 nsmul m n := Nat.mul m n
 nsmul_zero := Nat.zero_mul
 nsmul_succ := Nat.succ_mul
 add_left_cancel := addCancelCF
def addComm : AddCommMonoid Nat := addCancel.toAddCommMonoid
def addMonoid : AddMonoid Nat := addComm.toAddMonoid
def monoidZero : MonoidWithZero Nat where
 mul := Nat.mul
 mul_assoc := mulAssocCF
 one := 1
 zero := 0
 one_mul := Nat.one_mul
 mul_one := Nat.mul_one
 zero_mul := Nat.zero_mul
 mul_zero := Nat.mul_zero
 npow n a := Nat.pow a n
 npow_zero := Nat.pow_zero
 npow_succ := fun _ _ =>rfl
def zeroCF : Zero Nat := ⟨0⟩
def divCF : Div Nat := ⟨Nat.div⟩
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let pairs:List (Name×Name):=[(`Peanlib.CloudCleanNatClasses.addCancel,`Nat.instAddCancelCommMonoid),(`Peanlib.CloudCleanNatClasses.addComm,`Nat.instAddCommMonoid),(`Peanlib.CloudCleanNatClasses.monoidZero,`Nat.instMonoidWithZero),(`Peanlib.CloudCleanNatClasses.divCF,`Nat.instDiv)]
 for (x,y) in pairs do
  let .ok true:=Kernel.isDefEq env {} (mkConst x) (mkConst y) | throwError "instance mismatch {x} {y}"
  IO.println (x.toString ++ " exactly definitionally equals " ++ y.toString)
#print axioms addCancel
#print axioms addComm
#print axioms addMonoid
#print axioms monoidZero
#print axioms divCF
#print axioms zeroCF
end Peanlib.CloudCleanNatClasses
