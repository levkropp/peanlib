import ZModBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.ZModScope
open Peanlib.ZModBridge

theorem natCast_eq_zero_iff : ∀ (a b : Nat), zcast b a = zzero b ↔ b ∣ a := by
  intro a b
  exact
    (castZero (n := b) (a := a)).trans ((Replay.arithmetic a b (a%b) (remRealize a b)).trans (Peanlib.Compare.dvdIff b a))

theorem natCast_self : ∀ (n : Nat), zcast n n = zzero n := by
  intro n
  exact
    (castZero (n := n) (a := n)).mpr ((Replay.arithmetic n n (n%n) (remRealize n n)).mpr ⟨1,Nat.mul_one n⟩)

end Peanlib.ZModScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``ZMod.natCast_eq_zero_iff, ``Peanlib.ZModScope.natCast_eq_zero_iff), (``ZMod.natCast_self, ``Peanlib.ZModScope.natCast_self)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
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
