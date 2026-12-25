import RatSignedNormalizeBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatSignedNormalizeScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge

theorem num_dvd : ∀ (a : Int) {b : Int} (b0 : b≠0), idvd (divSigned a b).num a := by
  intro a b b0
  exact
    by
      have s := divAbsScale a b b0
      exact absDvdToInt ((Replay.arithmetic a.natAbs b.natAbs (Nat.gcd a.natAbs b.natAbs) (divSigned a b).num.natAbs (divSigned a b).den s.2.1 s.2.2).1)

theorem den_dvd : ∀ (a b : Int), idvd (Int.ofNat (divSigned a b).den) b := by
  intro a b
  exact
    by
      by_cases h : b=0
      · exact ⟨0,h.trans (Int.mul_zero _).symm⟩
      · have s := divAbsScale a b h
        exact absDvdToInt ((Replay.arithmetic a.natAbs b.natAbs (Nat.gcd a.natAbs b.natAbs) (divSigned a b).num.natAbs (divSigned a b).den s.2.1 s.2.2).2)

end Peanlib.RatSignedNormalizeScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.num_dvd, ``Peanlib.RatSignedNormalizeScope.num_dvd), (``Rat.den_dvd, ``Peanlib.RatSignedNormalizeScope.den_dvd)]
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
