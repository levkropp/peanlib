import Replay
import StarClosureHost
namespace Peanlib.CloudNatClosureOneSemantic
open Peanlib.CloudStarClosure
abbrev RawTarget := RawOne
abbrev Target := CodedOne
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `Replay.exportedNegative | throwError "missing PA export"
 let ty:=mkConst `Peanlib.CloudNatClosureOneSemantic.Target
 let .ok true:=Kernel.isDefEq env {} raw.type ty | throwError "full PA coded target mismatch"
 addDecl (.thmDecl {name:=`Peanlib.CloudNatClosureOneSemantic.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem rawToCoded : RawTarget→Target := oneRawToCoded
theorem codedToRaw : Target→RawTarget := oneCodedToRaw
theorem semantic : RawTarget↔Target := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : RawTarget := codedToRaw codedTarget
#print axioms codedTarget
#print axioms rawToCoded
#print axioms codedToRaw
#print axioms semantic
#print axioms sourceProof
end Peanlib.CloudNatClosureOneSemantic
