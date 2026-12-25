import RatCoreBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatCoreScope
open Peanlib.RatCoreBridge

theorem den_ne_zero : ∀ (q : Rat), q.den ≠ 0 := by
  intro q
  exact
    Replay.arithmetic q.den (denPos q)

theorem nn_den_ne_zero : ∀ (q : NNQ), nnden q ≠ 0 := by
  intro q
  exact
    Replay.arithmetic (nnden q) (denPos q.val)

theorem zero_ne_one : rzero ≠ rone := fun e => Replay.arithmetic 1 (Nat.succ_pos 0) ((Int.ofNat.inj (congrArg Rat.num e)).symm)

end Peanlib.RatCoreScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.den_ne_zero, ``Peanlib.RatCoreScope.den_ne_zero), (``NNRat.den_ne_zero, ``Peanlib.RatCoreScope.nn_den_ne_zero), (``Rat.zero_ne_one, ``Peanlib.RatCoreScope.zero_ne_one)]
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
