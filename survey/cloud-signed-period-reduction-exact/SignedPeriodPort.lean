import GroupPowerSignedAddPort
import IntDivGraph
namespace Peanlib.CloudSignedPeriod
open Peanlib.CloudGroupPower Peanlib.CloudGroupPowerBasic Peanlib.CloudGroupPowerSignedAdd
universe u
variable {G:Type u} [g:Group G]
local instance cleanDivInv : DivInvMonoid G := g.toDivInvMonoid
local instance cleanMonoid : Monoid G := g.toDivInvMonoid.toMonoid
local instance cleanMulOne : MulOneClass G := g.toDivInvMonoid.toMonoid.toMulOneClass
local instance cleanOne : One G := g.toDivInvMonoid.toMonoid.toMulOneClass.toOne
local instance cleanMul : Mul G := g.toDivInvMonoid.toMonoid.toMulOneClass.toMul
local instance cleanInv : Inv G := g.toDivInvMonoid.toInv
local instance cleanPowInt : Pow G Int := @ZPow.toPow G g.toDivInvMonoid.toZPow
local instance cleanPowNat : Pow G Nat := @NPow.toPow G g.toDivInvMonoid.toMonoid.toNPow
theorem signedPeriod {x:G} (m:Int) {n:Int} (h:x^n=1) : x^m=x^(m%n) := by
  calc
    x^m = x^(m%n+n*(m/n)) := congrArg (fun z:Int=>x^z) (Peanlib.SignedDiv.edivDecompose m n)
    _ = x^(m%n)*x^(n*(m/n)) := signedAddPower x _ _
    _ = x^(m%n)*(x^n)^(m/n) := congrArg (fun y:G=>x^(m%n)*y) (signedMulPower x n (m/n))
    _ = x^(m%n) := by rw [h,oneSignedPower,mul_one]
theorem naturalPeriod {x:G} (m:Int) {n:Nat} (h:x^n=1) : x^m=x^(m%(n:Int)) := by
  apply signedPeriod m
  exact (natCastZPower x n).trans h
end Peanlib.CloudSignedPeriod
