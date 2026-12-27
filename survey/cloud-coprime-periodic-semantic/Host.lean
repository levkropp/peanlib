import Replay
import GraphHost
import Mathlib.Data.Nat.Periodic
import Lean.Elab.Command
namespace Peanlib.CoprimePeriodicCloud
open Peanlib.Compare
abbrev C(a b:Nat):Prop:=∀ d,nDvd d a→nDvd d b→d=1
abbrev Target:=∀ a b,nPair (C a (b+a)→C a b) (C a b→C a (b+a))
abbrev RawTarget:=∀ a:Nat,Function.Periodic (Nat.Coprime a) a
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `Replay.exportedNegative | throwError "missing PA export"
 let ty:=mkConst `Peanlib.CoprimePeriodicCloud.Target
 let .ok true:=Kernel.isDefEq env {} raw.type ty | throwError "full PA periodic coprime target mismatch"
 addDecl (.thmDecl {name:=`Peanlib.CoprimePeriodicCloud.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem rawToCoded : RawTarget→Target := by
 intro raw a b no
 apply no
 · intro h
   exact (nCoprimeIff _ _).mpr (Eq.mp (raw a b) ((nCoprimeIff _ _).mp h))
 · intro h
   exact (nCoprimeIff _ _).mpr (Eq.mpr (raw a b) ((nCoprimeIff _ _).mp h))
theorem codedToRaw : Target→RawTarget := by
 intro h a b
 apply propext
 have k:=h a b
 constructor
 · intro p
   exact Stable.take (fun no=>k (fun l _=>no ((nCoprimeIff _ _).mp (l ((nCoprimeIff _ _).mpr p)))))
 · intro p
   exact Stable.take (fun no=>k (fun _ r=>no ((nCoprimeIff _ _).mp (r ((nCoprimeIff _ _).mpr p)))))
theorem semantic : RawTarget↔Target := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : RawTarget := codedToRaw codedTarget
#print axioms codedTarget
#print axioms rawToCoded
#print axioms codedToRaw
#print axioms semantic
#print axioms sourceProof
end Peanlib.CoprimePeriodicCloud
