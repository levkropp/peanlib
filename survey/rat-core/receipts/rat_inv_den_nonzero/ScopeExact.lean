import RatCoreBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatCoreScope
open Peanlib.RatCoreBridge

theorem den_inv_of_ne_zero : ∀ {q : Rat} (hq : q ≠ rzero), (rinv q).den = q.num.natAbs := by
  intro q hq
  exact
    by
      apply Replay.arithmetic q.num.natAbs q.den _ (invDenRel q)
      intro e
      apply hq
      exact zeroOfAbsDen e ((reducedRealize _ _ q.reduced) q.den (Eq.mpr (congrArg (fun n => dvdR q.den n) e) ⟨0,Nat.mul_zero _⟩) ⟨1,Nat.mul_one _⟩)

theorem inv_natCast_den_of_pos : ∀ {a : Nat} (ha0 : 0<a), (rinv (rnat a)).den=a := by
  intro a ha0
  exact
    Replay.arithmetic a 1 _ (invDenRel (rnat a)) (fun e => Nat.not_lt_zero _ (e ▸ ha0))

end Peanlib.RatCoreScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.den_inv_of_ne_zero, ``Peanlib.RatCoreScope.den_inv_of_ne_zero), (``Rat.inv_natCast_den_of_pos, ``Peanlib.RatCoreScope.inv_natCast_den_of_pos)]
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
