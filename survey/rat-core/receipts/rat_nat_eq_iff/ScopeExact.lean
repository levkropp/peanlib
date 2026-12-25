import RatCoreBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatCoreScope
open Peanlib.RatCoreBridge

theorem den_eq_one_iff : ∀ (r : Rat), r.den=1 ↔ rint r.num=r := by
  intro r
  exact
    by
      constructor
      · intro h; exact ratFields rfl ((Replay.arithmetic r.den 1).mp h)
      · intro h; exact (Replay.arithmetic r.den 1).mpr (congrArg Rat.den h)

theorem coe_int_num_of_den_eq_one : ∀ {q : Rat} (hq : q.den=1), rint q.num=q := by
  intro q hq
  exact
    ratFields rfl ((Replay.arithmetic q.den 1).mp hq)

theorem natCast_eq_one_iff : ∀ {n : Nat}, rnat n=rone ↔ n=1 := by
  intro n
  exact
    by
      constructor
      · intro h; exact (Replay.arithmetic n 1).mpr ((Int.ofNat.inj (congrArg Rat.num h)).symm)
      · intro h; exact congrArg rnat ((Replay.arithmetic n 1).mpr ((Replay.arithmetic n 1).mp h))

theorem natCast_injective : Function.Injective rnat := fun a b h => (Replay.arithmetic a b).mpr ((Int.ofNat.inj (congrArg Rat.num h)).symm)

end Peanlib.RatCoreScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.den_eq_one_iff, ``Peanlib.RatCoreScope.den_eq_one_iff), (``Rat.coe_int_num_of_den_eq_one, ``Peanlib.RatCoreScope.coe_int_num_of_den_eq_one), (``Rat.natCast_eq_one_iff, ``Peanlib.RatCoreScope.natCast_eq_one_iff), (``Rat.natCast_injective, ``Peanlib.RatCoreScope.natCast_injective)]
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
