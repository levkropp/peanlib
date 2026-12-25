import RatSignedNormalizeBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatSignedNormalizeScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge

theorem divInt_ne_zero_of_ne_zero : ∀ {n d : Int} (h : n≠0) (hd : d≠0), divSigned n d≠rzero := by
  intro n d h hd
  exact
    by
      intro e
      apply h
      apply natAbsZero
      have s := divAbsScale n d hd
      have k : (divSigned n d).num.natAbs=0 := congrArg (fun z : Rat => z.num.natAbs) e
      exact (Replay.arithmetic n.natAbs (Nat.gcd n.natAbs d.natAbs) (divSigned n d).num.natAbs s.1 s.2.1).mpr k

end Peanlib.RatSignedNormalizeScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.divInt_ne_zero_of_ne_zero, ``Peanlib.RatSignedNormalizeScope.divInt_ne_zero_of_ne_zero)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← withTransparency .all (isDefEq original.type saved.type) do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    let env ← getEnv
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? dest | throwError "proof missing"
    if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
    unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
    let assignment := Expr.letE `checked raw.type (mkConst dest) (.bvar 0) false
    let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
    IO.println s!"RAW_TYPE_DEPS {source} {(toJson rawDeps).compress}"
    logInfo m!"PA exact source type zero axioms: {source}"
