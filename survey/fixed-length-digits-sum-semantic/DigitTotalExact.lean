import Replay
import DigitTotalHost
namespace Peanlib.DigitTotalExact
open Peanlib.DigitTotalHost Peanlib.PrimorialChooseView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.DigitTotalHost.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full digit sum range PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.DigitTotalExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})



theorem exact : ∀ {b : Nat}, 1<b → ∀ l : Nat, cleanRange b (Nat.pow b l)=l*Nat.pow b (l-1)*chooseNat b 2 :=
  fun hb l => exactFrom laws hb l
end Peanlib.DigitTotalExact
#print axioms Peanlib.DigitTotalExact.exact
