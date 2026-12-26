import XgcdProjectionExact
import Lean.Util.CollectAxioms
namespace Peanlib.XgcdProjectionFresh
theorem val (x y:Nat) : Nat.xgcd x y=(Nat.gcdA x y,Nat.gcdB x y) := Peanlib.XgcdProjectionExact.exact_val x y
end Peanlib.XgcdProjectionFresh
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source:=`Nat.xgcd_val
  let proof:=`Peanlib.XgcdProjectionExact.exact_val
  let fresh:=`Peanlib.XgcdProjectionFresh.val
  let some (.thmInfo raw):=env.find? source | throwError "source missing"
  let some (.thmInfo saved):=env.find? proof | throwError "saved missing"
  let some (.thmInfo checked):=env.find? fresh | throwError "fresh missing"
  let .ok true:=Kernel.isDefEq env {} raw.type saved.type | throwError "saved full raw type mismatch"
  let .ok true:=Kernel.isDefEq env {} raw.type checked.type | throwError "fresh full raw type mismatch"
  let mut deps:Array Name:=#[]
  for c in raw.type.getUsedConstants do
    for a in ←collectAxioms c do
      unless deps.contains a do deps:=deps.push a
  unless deps.isEmpty do throwError "original raw type axioms {deps}"
  unless (←collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  unless (←collectAxioms fresh).isEmpty do throwError "fresh theorem axioms"
  unless saved.value.getUsedConstants.contains `Replay.exportedNegative do throwError "prior actual PA negative export missing directly"
  unless saved.value.getUsedConstants.contains `Peanlib.XgcdProjectionFormal.exportedNegative do throwError "new actual composed negative export missing directly"
  let mut q:=#[fresh]
  let mut visited:Std.HashSet Name:={}
  while q.size>0 do
    let n:=q.back!
    q:=q.pop
    if visited.contains n then continue
    visited:=visited.insert n
    if n==source then throwError "original source proof occurs transitively"
    if let some decl:=env.find? n then
      q:=q++decl.type.getUsedConstants
      if let some val:=decl.value? (allowOpaque:=true) then q:=q++val.getUsedConstants
  for n in #[`Replay.paProof,`XgcdProjectionLinked.paProof,`Peanlib.XgcdProjectionFormal.fullDerivation,`Peanlib.XgcdProjectionFormal.exportedNegative] do
    unless visited.contains n do throwError "missing actual formal PA dependency {n}"
  logInfo m!"fresh direct exact zero-axiom: {source}; original source absent opaque-inclusively; all PA derivations and composed export reached; visited {visited.size}"
