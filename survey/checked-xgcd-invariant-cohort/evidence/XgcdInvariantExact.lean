import Replay
import XgcdInvariantHost
namespace Peanlib.XgcdInvariantExact
open Peanlib.XgcdTrace Peanlib.XgcdInvariantHost Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem exact_private (x y:Nat) {r b:Nat} {s t u v:Int}
    (P:Int.ofNat r=(x:Int)*s+(y:Int)*t) (Q:Int.ofNat b=(x:Int)*u+(y:Int)*v) :
    Int.ofNat (Nat.xgcdAux r s t b u v).1=(x:Int)*(Nat.xgcdAux r s t b u v).2.1+(y:Int)*(Nat.xgcdAux r s t b u v).2.2 := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro T rest;apply rest
  intro S rest;apply rest
  intro B rest;apply rest
  intro E rest;apply rest
  intro IB rest;apply rest
  intro IR ITr
  exact deny (invariantFromLaws T S B E IB IR ITr x y r b s t u v P Q)
end Peanlib.XgcdInvariantExact
#print axioms Peanlib.XgcdInvariantExact.exact_private
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source:=Name.str (Name.str (Name.num `_private.Mathlib.Data.Int.GCD 0) "Nat") "xgcdAux_P"
  unless source.toString=="_private.Mathlib.Data.Int.GCD.0.Nat.xgcdAux_P" do throwError "private source name mismatch"
  let proof:=`Peanlib.XgcdInvariantExact.exact_private
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved missing"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "raw exact type differs: {raw.type} vs {clean.type}"
  unless (←collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  let mut deps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for a in ←collectAxioms c do
      unless deps.contains a do deps:=deps.push a
  logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
