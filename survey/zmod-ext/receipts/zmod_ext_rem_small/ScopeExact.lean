import ZModExtBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.ZModExtScope
open Peanlib.ZModBridge Peanlib.ZModExtBridge

theorem natCast_rightInverse : ∀ {n : Nat} [hn : @NeZero Nat ⟨0⟩ n], Function.RightInverse ZMod.val (zcast n) := by
  intro n hn
  exact
    fun a => (posCastVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))).mpr (Replay.arithmetic a.val n _ (remRealize _ _) (posVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))))

theorem natCast_zmod_surjective : ∀ {n : Nat} [hn : @NeZero Nat ⟨0⟩ n], Function.Surjective (zcast n) := by
  intro n hn
  exact
    fun a => ⟨a.val,(posCastVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))).mpr (Replay.arithmetic a.val n _ (remRealize _ _) (posVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn))))⟩

theorem val_eq_one : ∀ {n : Nat} (_ : 1 < n) (a : ZMod n), a.val = 1 ↔ a = zone n := by
  intro n h a
  have e := (oneVal n).trans (Replay.arithmetic 1 n _ (remRealize _ _) h)
  exact ⟨fun j => (posValEq a (zone n) (Nat.lt_trans (Nat.succ_pos 0) h)).mp (j.trans e.symm),fun j => (congrArg (@ZMod.val n) j).trans e⟩

theorem val_one_ne_one : ∀ {n : Nat}, n ≠ 1 → (zone n).val = 1 := by
  intro n h
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => exact False.elim (h rfl)
    | succ n => exact (oneVal _).trans (Replay.arithmetic 1 _ _ (remRealize _ _) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))

theorem val_ofNat_of_lt : ∀ {n a : Nat} [a.AtLeastTwo] (han : a < n), (zcast n a).val = a := by
  intro n a inst_2 han
  exact
    (castVal n a).trans (Replay.arithmetic a n _ (remRealize _ _) han)

theorem val_cast_eq_val_of_lt : ∀ {m n : Nat} [hm : @NeZero Nat ⟨0⟩ m] {a : ZMod m} (h : a.val < n), (zcastTo m n a).val = a.val := by
  intro m n hm a h
  exact
    (congrArg (@ZMod.val n) (posCastTo a (posOfNe (@NeZero.ne Nat ⟨0⟩ m hm)))).trans ((castVal n a.val).trans (Replay.arithmetic a.val n _ (remRealize _ _) h))

end Peanlib.ZModExtScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``ZMod.natCast_rightInverse, ``Peanlib.ZModExtScope.natCast_rightInverse), (``ZMod.natCast_zmod_surjective, ``Peanlib.ZModExtScope.natCast_zmod_surjective), (``ZMod.val_eq_one, ``Peanlib.ZModExtScope.val_eq_one), (``ZMod.val_one'', ``Peanlib.ZModExtScope.val_one_ne_one), (``ZMod.val_ofNat_of_lt, ``Peanlib.ZModExtScope.val_ofNat_of_lt), (``ZMod.val_cast_eq_val_of_lt, ``Peanlib.ZModExtScope.val_cast_eq_val_of_lt)]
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
