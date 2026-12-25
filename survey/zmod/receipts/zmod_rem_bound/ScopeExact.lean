import ZModBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.ZModScope
open Peanlib.ZModBridge

theorem val_lt : ∀ {n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod n), a.val < n := by
  intro n hn a
  exact
    by
      have h := posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ h)
      | succ n => exact Replay.arithmetic a.val n.succ a.val ⟨fun e => False.elim (Nat.noConfusion e),fun _ => ⟨a.isLt,0,by rw [Nat.mul_zero,Nat.zero_add]⟩⟩ h

end Peanlib.ZModScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``ZMod.val_lt, ``Peanlib.ZModScope.val_lt)]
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
