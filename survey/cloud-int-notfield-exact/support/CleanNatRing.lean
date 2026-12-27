import CleanClasses
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.CharZero.Defs
namespace Peanlib.CleanNatRing
open Peanlib.CloudCleanNatClasses
set_option warn.classDefReducibility false
theorem addMulCF (a b c : Nat) : (a+b)*c=a*c+b*c :=
 (Nat.mul_comm _ _).trans ((Nat.mul_add c a b).trans ((congrArg (fun q=>q+c*b) (Nat.mul_comm c a)).trans (congrArg (fun q=>a*c+q) (Nat.mul_comm c b))))
def semiring : Semiring Nat where
 __ := addComm
 __ := monoidZero
 left_distrib := Nat.mul_add
 right_distrib := addMulCF
 natCast := id
 natCast_zero := rfl
 natCast_succ _ := rfl
def partialOrder : PartialOrder Nat where
 le := Nat.le
 lt := Nat.lt
 le_refl := Nat.le_refl
 le_trans _ _ _ := Nat.le_trans
 le_antisymm _ _ := Nat.le_antisymm
 lt_iff_le_not_ge _ _ := Nat.lt_iff_le_and_not_ge
abbrev addWithOne := semiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 for (x,y) in [(`Peanlib.CleanNatRing.semiring,`Nat.instSemiring)] do
  let .ok true:=Kernel.isDefEq env {} (mkConst x) (mkConst y) | throwError "actual Nat semiring mismatch"
  IO.println "actual Nat semiring kernel defeq"
#print axioms semiring
#print axioms partialOrder
#print axioms addWithOne
end Peanlib.CleanNatRing
