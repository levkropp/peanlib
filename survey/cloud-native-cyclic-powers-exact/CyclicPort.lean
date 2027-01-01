import CastMapPrimePort
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
namespace Peanlib.CloudCyclicSubgroupFinite
open Peanlib.CloudNatCastMapPrime
universe u
set_option linter.unusedSectionVars false
section Mul
variable {G:Type u} [g:Group G]
local instance (priority:=4000) cleanDiv : DivInvMonoid G := g.toDivisionMonoid.toDivInvMonoid
local instance (priority:=4000) cleanInv : Inv G := (cleanDiv).toInv
local instance (priority:=4000) cleanMon : Monoid G := (cleanDiv).toMonoid
local instance (priority:=4000) cleanOne : One G := (cleanMon).toMulOneClass.toOne
local instance (priority:=4000) cleanMul : Mul G := (cleanMon).toSemigroup.toMul
local instance (priority:=4000) cleanNPow : Pow G Nat := ⟨fun a n=>cleanMon.toNPow.npow n a⟩
local instance (priority:=4000) cleanZPow : Pow G Int := ⟨fun a n=>cleanDiv.toZPow.zpow n a⟩
private theorem natZPower (a:G) (n:Nat) : a^(n:Int)=a^n := by
  refine propagate (fun k=>a^(k:Int)=a^k) ?_ ?_ n
  · exact (cleanDiv.zpow_zero' a).trans (pow_zero a).symm
  · intro k h;exact (cleanDiv.zpow_succ' k a).trans ((congrArg (fun x=>x*a) h).trans (pow_succ a k).symm)
private theorem negZPower (a:G) (n:Nat) : a^(Int.negSucc n)=(a^(n+1))⁻¹ :=
  (cleanDiv.zpow_neg' n a).trans (congrArg Inv.inv (natZPower a n.succ))
theorem natPowersMem (a:G) (k:Nat) : ∃ n:Int,a^n=a^k :=
  ⟨Int.ofNat k,natZPower a k⟩
end Mul
section Add
variable {G:Type u} [g:AddGroup G]
local instance (priority:=4000) cleanZero : Zero G := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
local instance (priority:=4000) cleanAdd : Add G := g.toSubNegMonoid.toAddMonoid.toAddSemigroup.toAdd
local instance (priority:=4000) cleanNeg : Neg G := g.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanNSmul : SMul Nat G := ⟨fun n a=>g.toSubNegMonoid.toAddMonoid.toNSMul.nsmul n a⟩
local instance (priority:=4000) cleanZSmul : SMul Int G := ⟨fun n a=>g.toSubNegMonoid.toZSMul.zsmul n a⟩
private theorem natZSmul (a:G) (n:Nat) : (n:Int)•a=n•a := by
  refine propagate (fun k=>(k:Int)•a=k•a) ?_ ?_ n
  · exact (g.toSubNegMonoid.zsmul_zero' a).trans (zero_nsmul a).symm
  · intro k h;exact (g.toSubNegMonoid.zsmul_succ' k a).trans ((congrArg (fun x=>x+a) h).trans (succ_nsmul a k).symm)
private theorem negZSmul (a:G) (n:Nat) : Int.negSucc n•a=-(n.succ•a) :=
  (g.toSubNegMonoid.zsmul_neg' n a).trans (congrArg Neg.neg (natZSmul a n.succ))
theorem natMultiplesMem (a:G) (k:Nat) : ∃ n:Int,n•a=k•a :=
  ⟨Int.ofNat k,natZSmul a k⟩
end Add
private theorem natMulComm (a b:Nat) : a*b=b*a := by
  refine propagate (fun k=>k*b=b*k) ?_ ?_ a
  · rw [Nat.zero_mul,Nat.mul_zero]
  · intro k ih;rw [Nat.succ_mul,Nat.mul_succ,ih]
private theorem intMulComm (a b : Int) : Int.mul a b=Int.mul b a := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact congrArg Int.ofNat (natMulComm a b)
    | negSucc b => exact congrArg Int.negOfNat (natMulComm a b.succ)
  | negSucc a =>
    cases b with
    | ofNat b => exact congrArg Int.negOfNat (natMulComm a.succ b)
    | negSucc b => exact congrArg Int.ofNat (natMulComm a.succ b.succ)
theorem intMemMultiples {a b:Int} : (∃ k:Int, Int.mul k a=b) ↔ a∣b :=
  ⟨fun ⟨k,e⟩=>⟨k,e.symm.trans (intMulComm k a)⟩,
   fun ⟨k,e⟩=>⟨k,(intMulComm k a).trans e.symm⟩⟩
#print axioms natPowersMem
#print axioms natMultiplesMem
#print axioms intMemMultiples
end Peanlib.CloudCyclicSubgroupFinite
