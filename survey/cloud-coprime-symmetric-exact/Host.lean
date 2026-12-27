import Replay
import GraphHost
import Mathlib.Data.Nat.GCD.Basic
import Lean.Elab.Command
namespace Peanlib.CoprimeCloud
open Peanlib.Compare
abbrev C(a b:Nat):Prop:=∀ d,nDvd d a→nDvd d b→d=1
abbrev Target:=∀ a b,C a b→C b a
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `Replay.exportedNegative | throwError "missing PA export"
 let ty:=mkConst `Peanlib.CoprimeCloud.Target
 let .ok true:=Kernel.isDefEq env {} raw.type ty | throwError "full PA coprimality symmetry target mismatch"
 addDecl (.thmDecl {name:=`Peanlib.CoprimeCloud.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem exact : Std.Symm Nat.Coprime := ⟨fun a b h=>(nCoprimeIff b a).mp (certified a b ((nCoprimeIff a b).mpr h))⟩
#print axioms certified
#print axioms exact
end Peanlib.CoprimeCloud
