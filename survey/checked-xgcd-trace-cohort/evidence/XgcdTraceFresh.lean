import XgcdTraceExact
import Lean.Util.CollectAxioms
namespace Peanlib.XgcdTraceFresh
-- These are direct source-typed declarations: raw types and saved proofs are axiom-free.
theorem zero {s t:Int} {b:Nat} {u v:Int} : Nat.xgcdAux 0 s t b u v=(b,u,v) :=
  Peanlib.XgcdTraceExact.exact_zero
theorem recursive {r:Nat} {s t:Int} {b:Nat} {u v:Int} (h:0<r) : Nat.xgcdAux r s t b u v=Nat.xgcdAux (b%r) (u-(b/r:Nat)*s) (v-(b/r:Nat)*t) r s t :=
  Peanlib.XgcdTraceExact.exact_rec h
theorem gcdA_zero_left {s:Nat} : Nat.gcdA 0 s=0 := Peanlib.XgcdTraceExact.exact_gcdA_zero_left
theorem gcdB_zero_left {s:Nat} : Nat.gcdB 0 s=1 := Peanlib.XgcdTraceExact.exact_gcdB_zero_left
theorem gcdA_zero_right {s:Nat} (h:s≠0) : Nat.gcdA s 0=1 := Peanlib.XgcdTraceExact.exact_gcdA_zero_right h
theorem gcdB_zero_right {s:Nat} (h:s≠0) : Nat.gcdB s 0=0 := Peanlib.XgcdTraceExact.exact_gcdB_zero_right h
end Peanlib.XgcdTraceFresh
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof,fresh) in [(`Nat.xgcd_zero_left,`Peanlib.XgcdTraceExact.exact_zero,`Peanlib.XgcdTraceFresh.zero),(`Nat.xgcdAux_rec,`Peanlib.XgcdTraceExact.exact_rec,`Peanlib.XgcdTraceFresh.recursive),(`Nat.gcdA_zero_left,`Peanlib.XgcdTraceExact.exact_gcdA_zero_left,`Peanlib.XgcdTraceFresh.gcdA_zero_left),(`Nat.gcdB_zero_left,`Peanlib.XgcdTraceExact.exact_gcdB_zero_left,`Peanlib.XgcdTraceFresh.gcdB_zero_left),(`Nat.gcdA_zero_right,`Peanlib.XgcdTraceExact.exact_gcdA_zero_right,`Peanlib.XgcdTraceFresh.gcdA_zero_right),(`Nat.gcdB_zero_right,`Peanlib.XgcdTraceExact.exact_gcdB_zero_right,`Peanlib.XgcdTraceFresh.gcdB_zero_right)] do
    let some (.thmInfo raw) := env.find? source | throwError "source declaration missing"
    let some (.thmInfo saved) := env.find? proof | throwError "saved declaration missing"
    let some (.thmInfo checked) := env.find? fresh | throwError "fresh declaration missing"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "saved raw type differs"
    let .ok true := Kernel.isDefEq env {} raw.type checked.type | throwError "fresh raw type differs"
    let mut deps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for a in ←collectAxioms c do
        unless deps.contains a do deps:=deps.push a
    unless deps.isEmpty do throwError "raw type not axiom-free {deps}"
    unless (←collectAxioms proof).isEmpty do throwError "saved theorem axioms"
    unless (←collectAxioms fresh).isEmpty do throwError "fresh theorem axioms"
    unless saved.value.getUsedConstants.contains `Replay.exportedNegative do throwError "direct actual PA negative export absent"
    let mut queue := #[fresh]
    let mut visited : Std.HashSet Name := {}
    let mut exportReached := false
    while queue.size>0 do
      let n:=queue.back!
      queue:=queue.pop
      if visited.contains n then continue
      visited:=visited.insert n
      if n==source then throwError "original source proof occurs transitively"
      if n==`Replay.exportedNegative then exportReached:=true
      if let some decl:=env.find? n then
        queue:=queue++decl.type.getUsedConstants
        if let some value:=decl.value? (allowOpaque:=true) then queue:=queue++value.getUsedConstants
    unless exportReached do throwError "actual PA negative export absent transitively"
    logInfo m!"fresh direct exact zero-axiom: {source}; original source absent opaque-inclusively; PA export reached; visited {visited.size}"
