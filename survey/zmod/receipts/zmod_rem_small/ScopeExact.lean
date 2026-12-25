import ZModBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.ZModScope
open Peanlib.ZModBridge

theorem val_natCast_of_lt : ∀ {n a : Nat} (h : a < n), (zcast n a).val = a := by
  intro n a h
  exact
    by
      rw [castVal]
      exact Replay.arithmetic a n _ (remRealize a n) h

theorem val_cast_of_lt : ∀ {n a : Nat} (h : a < n), (zcast n a).val = a := by
  intro n a h
  exact
    by
      rw [castVal]
      exact Replay.arithmetic a n _ (remRealize a n) h

theorem natCast_zmod_val : ∀ {n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod n), zcast n a.val = a := by
  intro n hn a
  exact
    (posCastVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))).mpr (Replay.arithmetic a.val n _ (remRealize _ _) (posVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))))

theorem val_add_of_lt : ∀ {n : Nat} {a b : ZMod n} (h : a.val+b.val < n), (zadd n a b).val = a.val+b.val := by
  intro n a b h
  exact
    (posAddVal a b (Nat.lt_of_le_of_lt (Nat.zero_le _) h)).trans (Replay.arithmetic _ n _ (remRealize _ _) h)

theorem val_mul_of_lt : ∀ {n : Nat} {a b : ZMod n} (h : a.val*b.val < n), (zmul n a b).val = a.val*b.val := by
  intro n a b h
  exact
    (posMulVal a b (Nat.lt_of_le_of_lt (Nat.zero_le _) h)).trans (Replay.arithmetic _ n _ (remRealize _ _) h)

theorem val_one : ∀ (n : Nat) [Fact (1 < n)], (zone n).val = 1 := by
  intro n inst_1
  exact
    (oneVal n).trans (Replay.arithmetic 1 n _ (remRealize _ _) (Fact.out (p := 1 < n)))

end Peanlib.ZModScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``ZMod.val_natCast_of_lt, ``Peanlib.ZModScope.val_natCast_of_lt), (``ZMod.val_cast_of_lt, ``Peanlib.ZModScope.val_cast_of_lt), (``ZMod.natCast_zmod_val, ``Peanlib.ZModScope.natCast_zmod_val), (``ZMod.val_add_of_lt, ``Peanlib.ZModScope.val_add_of_lt), (``ZMod.val_mul_of_lt, ``Peanlib.ZModScope.val_mul_of_lt), (``ZMod.val_one, ``Peanlib.ZModScope.val_one)]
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
