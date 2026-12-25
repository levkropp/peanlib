import RatCoreBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatCoreScope
open Peanlib.RatCoreBridge

theorem inv_intCast_den : ∀ (a : Int), (rinv (rint a)).den = if a=0 then 1 else a.natAbs := by
  intro a
  exact
    by
      have h := Replay.arithmetic a.natAbs 1 (rinv (rint a)).den (reducedRealize _ _ (rint a).reduced) (invDenRel (rint a))
      by_cases e : a=0
      · rw [if_pos e]; exact h.1 ((absEqZero (a := a)).mpr e)
      · rw [if_neg e]; exact h.2 (fun x => e (natAbsZero x))

theorem inv_natCast_den : ∀ (a : Nat), (rinv (rnat a)).den = if a=0 then 1 else a := by
  intro a
  exact
    by
      have h := Replay.arithmetic a 1 (rinv (rnat a)).den (reducedRealize _ _ (rnat a).reduced) (invDenRel (rnat a))
      by_cases e : a=0
      · rw [if_pos e]; exact h.1 e
      · rw [if_neg e]; exact h.2 e

end Peanlib.RatCoreScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.inv_intCast_den, ``Peanlib.RatCoreScope.inv_intCast_den), (``Rat.inv_natCast_den, ``Peanlib.RatCoreScope.inv_natCast_den)]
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
