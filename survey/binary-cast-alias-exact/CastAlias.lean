import Cert
namespace Peanlib.BinaryCastAlias
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedQuad.Difference
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev C := Peanlib.CheckedQuadPort.certificate

theorem exactZero : ofNatClean 0 = (0:Num) := (nEqNatCF C _ _).mp (ofNatCF C 0)
theorem exactOne : ofNatClean 1 = (1:Num) := (nEqNatCF C _ _).mp (ofNatCF C 1)
theorem exactToZ : ∀ n:Nat, (ofNatClean n).toZNum=ofIntClean (Int.ofNat n) := by
  intro n
  apply (zIntInjCF C.g _ _).mp
  rw [zToVal,ofNatCF C,ofIntCF C]

theorem exactNatZ : ∀ n:Nat, (ofNatClean n).toZNum=intCastClean (Int.ofNat n) := by
  intro n
  apply (zIntInjCF C.g _ _).mp
  rw [zToVal,ofNatCF C,castToIntCF C]

end Peanlib.BinaryCastAlias
#print axioms Peanlib.BinaryCastAlias.exactZero
#print axioms Peanlib.BinaryCastAlias.exactOne
#print axioms Peanlib.BinaryCastAlias.exactToZ
#print axioms Peanlib.BinaryCastAlias.exactNatZ






