import ZModUnitSupport
import Lean.Util.CollectAxioms
def rawZUnit (n:Nat) (a:ZMod n):Prop := IsUnit a
def rawZPow (n k:Nat) (a:ZMod n):ZMod n := a^k
def rawZMonoid (n:Nat):Monoid (ZMod n):=inferInstance
open Lean Elab Command in
run_cmd do
  for (raw,clean) in [(`rawZUnit,`Peanlib.ZModInt.zunit),(`rawZPow,`Peanlib.ZModInt.zpow),(`rawZMonoid,`Peanlib.ZModInt.zmonoid),(`Nat.Prime,`Peanlib.ZModInt.znatPrime)] do
    let env ← getEnv
    let .ok v := Kernel.isDefEq env {} (mkConst raw) (mkConst clean) | throwError "kernel check error"
    logInfo m!"definition exact: {raw}, {clean}, {v}; clean axioms {← collectAxioms clean}"
