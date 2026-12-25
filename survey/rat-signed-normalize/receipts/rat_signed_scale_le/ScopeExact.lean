import RatSignedNormalizeBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatSignedNormalizeScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge

theorem mkRat_nonneg_iff : ∀ (a : Int) {b : Nat} (hb : b≠0), rle rzero (normSigned a b) ↔ 0≤a := by
  intro a b hb
  exact
    by
      let q := normSigned a b
      have s := normSignedCoords a b hb
      have t := Replay.arithmetic (ineg a) (ipos a) (Nat.gcd a.natAbs b) (ineg q.num) (ipos q.num) s.1 s.2.2 s.2.1
      exact (ratNonnegSign q).trans (t.trans (intNonnegSign a).symm)

theorem mkRat_nonpos_iff : ∀ (a : Int) {b : Nat} (hb : b≠0), rle (normSigned a b) rzero ↔ a≤0 := by
  intro a b hb
  exact
    by
      let q := normSigned a b
      have s := normSignedCoords a b hb
      have t := Replay.arithmetic (ipos a) (ineg a) (Nat.gcd a.natAbs b) (ipos q.num) (ineg q.num) s.1 s.2.1 s.2.2
      exact (ratNonposSign q).trans (t.trans (intNonposSign a).symm)

theorem mkRat_nonneg : ∀ {a : Int} (ha : 0≤a) (b : Nat), rle rzero (normSigned a b) := by
  intro a ha b
  exact
    by
      by_cases hb : b=0
      · rw [hb,normZeroDen]; rfl
      · let q := normSigned a b
        have s := normSignedCoords a b hb
        have t := Replay.arithmetic (ineg a) (ipos a) (Nat.gcd a.natAbs b) (ineg q.num) (ipos q.num) s.1 s.2.2 s.2.1
        exact (ratNonnegSign q).mpr (t.mpr ((intNonnegSign a).mp ha))

theorem mkRat_nonpos : ∀ {a : Int} (ha : a≤0) (b : Nat), rle (normSigned a b) rzero := by
  intro a ha b
  exact
    by
      by_cases hb : b=0
      · rw [hb,normZeroDen]; rfl
      · let q := normSigned a b
        have s := normSignedCoords a b hb
        have t := Replay.arithmetic (ipos a) (ineg a) (Nat.gcd a.natAbs b) (ipos q.num) (ineg q.num) s.1 s.2.1 s.2.2
        exact (ratNonposSign q).mpr (t.mpr ((intNonposSign a).mp ha))

end Peanlib.RatSignedNormalizeScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.mkRat_nonneg_iff, ``Peanlib.RatSignedNormalizeScope.mkRat_nonneg_iff), (``Rat.mkRat_nonpos_iff, ``Peanlib.RatSignedNormalizeScope.mkRat_nonpos_iff), (``Rat.mkRat_nonneg, ``Peanlib.RatSignedNormalizeScope.mkRat_nonneg), (``Rat.mkRat_nonpos, ``Peanlib.RatSignedNormalizeScope.mkRat_nonpos)]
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
