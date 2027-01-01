import PrimePowerPort
import Mathlib.Algebra.Group.NatPowAssoc
namespace Peanlib.CloudPowerAssoc
universe u
variable {M:Type u} [Monoid M]
theorem monoAssoc : NatPowAssoc M where
  npow_add m n a := Peanlib.CloudPrimePowerGeneric.addPow a m n
  npow_zero := pow_zero
  npow_one := pow_one
#print axioms monoAssoc
end Peanlib.CloudPowerAssoc
