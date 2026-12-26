import XgcdInvariantExact
import Lean.Util.CollectAxioms
namespace Peanlib.XgcdInvariantFresh
theorem invariant (x y:Nat) {r b:Nat} {s t u v:Int}
    (P:Int.ofNat r=(x:Int)*s+(y:Int)*t) (Q:Int.ofNat b=(x:Int)*u+(y:Int)*v) :
    Int.ofNat (Nat.xgcdAux r s t b u v).1=(x:Int)*(Nat.xgcdAux r s t b u v).2.1+(y:Int)*(Nat.xgcdAux r s t b u v).2.2 :=
  Peanlib.XgcdInvariantExact.exact_private x y P Q
end Peanlib.XgcdInvariantFresh
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := (Name.str (Name.str (Name.num `_private.Mathlib.Data.Int.GCD 0) "Nat") "xgcdAux_P")
  unless ("`" ++ source.toString) == "`_private.Mathlib.Data.Int.GCD.0.Nat.xgcdAux_P" do throwError "private source canonical kernel name mismatch"
  let proof := `Peanlib.XgcdInvariantExact.exact_private
  let fresh := `Peanlib.XgcdInvariantFresh.invariant
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo saved) := env.find? proof | throwError "saved missing"
  let some (.thmInfo exact) := env.find? fresh | throwError "fresh missing"
  let .ok true:=Kernel.isDefEq env {} raw.type saved.type | throwError "saved raw full type mismatch"
  let .ok true:=Kernel.isDefEq env {} raw.type exact.type | throwError "fresh raw full type mismatch"
  let mut deps:Array Name:=#[]
  for c in raw.type.getUsedConstants do
    for a in ←collectAxioms c do
      unless deps.contains a do deps:=deps.push a
  unless deps.isEmpty do throwError "raw original type axioms {deps}"
  unless (←collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  unless (←collectAxioms fresh).isEmpty do throwError "fresh theorem axioms"
  unless saved.value.getUsedConstants.contains `Replay.exportedNegative do throwError "direct actual PA export missing"
  let mut q:=#[fresh]
  let mut visited:Std.HashSet Name:={}
  let mut exportReached:=false
  while q.size>0 do
    let n:=q.back!
    q:=q.pop
    if visited.contains n then continue
    visited:=visited.insert n
    if n==source then throwError "private original source proof occurs transitively"
    if n==`Replay.exportedNegative then exportReached:=true
    if let some decl:=env.find? n then
      q:=q++decl.type.getUsedConstants
      if let some val:=decl.value? (allowOpaque:=true) then q:=q++val.getUsedConstants
  unless exportReached do throwError "actual PA export absent transitively"
  logInfo m!"fresh direct exact zero-axiom: {source}; original source absent opaque-inclusively; PA export reached; visited {visited.size}"
