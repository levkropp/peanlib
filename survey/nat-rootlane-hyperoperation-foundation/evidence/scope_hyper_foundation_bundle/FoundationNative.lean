import Replay
import HyperTraceView
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.HyperFoundationNative
open Peanlib.ScopeListSum Peanlib.HyperTraceView
abbrev Bundle : Prop := NPair HTot (NPair HUnique (NPair HBase0 (NPair HBase1 (NPair HBase2 (NPair HBase3 (NPair HRec (NPair HInv (NPair HVal0 (NPair HVal1 (NPair HVal2 HVal3))))))))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "PA proof missing"
  let ty := mkConst `Peanlib.HyperFoundationNative.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA hyperoperation graph interpretation type mismatch"
  addDecl (.thmDecl {name := `Peanlib.HyperFoundationNative.foundation, levelParams := [],type := ty,value := mkConst `Replay.exportedNegative})
  IO.println "Full PA unrestricted hyperoperation foundation kernel interpretation checked"
end Peanlib.HyperFoundationNative
#print axioms Peanlib.HyperFoundationNative.foundation
