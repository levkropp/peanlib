import ZModMapHomExact
import ZModXgcdReplay_458331cfd9516096
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
open Peanlib.ZModInt

def rawUnitsHom (n m:Nat) (h:n∣m):=ZMod.unitsMap h
def cleanUnitsHom (n m:Nat) (h:n∣m):=zunitsMapHom Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative m n h
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let .ok v := Kernel.isDefEq env {} (mkConst `rawUnitsHom) (mkConst `cleanUnitsHom) | throwError "kernel check error"
  logInfo m!"whole units map hom structure exact: {v}; clean axioms {← collectAxioms `cleanUnitsHom}"
