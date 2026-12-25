import ZModMapSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
open Peanlib.ZModInt
#check @Units.map
#print axioms Units.map
def rawUnitsMap (n m:Nat) (h:n∣m) (a:Units (ZMod m)):=ZMod.unitsMap h a
def cleanUnitsMap (n m:Nat) (h:n∣m) (a:zunits m):=zunitsMap Replay_divext_auto_8023228f2c6e6f69.exportedNegative m n h a
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let .ok v := Kernel.isDefEq env {} (mkConst `rawUnitsMap) (mkConst `cleanUnitsMap) | throwError "kernel rejected conversion"
  logInfo m!"whole units map application defeq {v}; clean axioms {← collectAxioms `cleanUnitsMap}"
