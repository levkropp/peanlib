import Replay
import HyperArithmeticView
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.HyperLawsNative
open Peanlib.ScopeListSum Peanlib.HyperTraceView Peanlib.HyperArithmeticView
abbrev Bundle : Prop := NPair AppendLaw (NPair PowUnique (NPair HBase0 (NPair HBase1 (NPair HBase2 (NPair HBase3 (NPair HRec (NPair HOne (NPair HTwo (NPair HThree (NPair HSelf (NPair HFour (NPair HOneHigher (HZeroHigher)))))))))))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "PA proof missing"
  let ty := mkConst `Peanlib.HyperLawsNative.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA hyperoperation arithmetic law interpretation type mismatch"
  addDecl (.thmDecl {name := `Peanlib.HyperLawsNative.laws, levelParams := [],type := ty,value := mkConst `Replay.exportedNegative})
  IO.println "Full PA seven hyperoperation arithmetic law kernel interpretation checked"
end Peanlib.HyperLawsNative
#print axioms Peanlib.HyperLawsNative.laws
