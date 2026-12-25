import RatSignedNormalizeBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatSignedNormalizeScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge

theorem divInt_one : ∀ (n : Int), divSigned n 1=rint n := by
  intro n
  exact
    normSignedCoprime n 1 (fun e => Nat.noConfusion e) ((Replay.arithmetic (n).natAbs 1 (Nat.gcd (n).natAbs 1) (gcdGraph _ _)).mp (reducedRealize _ _ (gcdOne (n).natAbs)))

theorem intCast_eq_divInt : ∀ (z : Int), rint z=divSigned z 1 := by
  intro z
  exact
    (normSignedCoprime z 1 (fun e => Nat.noConfusion e) ((Replay.arithmetic (z).natAbs 1 (Nat.gcd (z).natAbs 1) (gcdGraph _ _)).mp (reducedRealize _ _ (gcdOne (z).natAbs)))).symm

theorem divInt_one_one : divSigned 1 1=rone := normSignedCoprime 1 1 (fun e => Nat.noConfusion e) ((Replay.arithmetic ((1 : Int)).natAbs 1 (Nat.gcd ((1 : Int)).natAbs 1) (gcdGraph _ _)).mp (reducedRealize _ _ (gcdOne ((1 : Int)).natAbs)))

theorem neg_def : ∀ (q : Rat), rneg q=divSigned (Int.neg q.num) (Int.ofNat q.den) := by
  intro q
  exact
    by
      have h : Nat.Coprime (Int.neg q.num).natAbs q.den := Eq.mpr (congrArg (fun x => Nat.Coprime x q.den) (absNeg q.num)) q.reduced
      have e := (Replay.arithmetic (Int.neg q.num).natAbs q.den (Nat.gcd (Int.neg q.num).natAbs q.den) (gcdGraph _ _)).mp (reducedRealize _ _ h)
      exact (normSignedCoprime (Int.neg q.num) q.den q.den_nz e).symm

end Peanlib.RatSignedNormalizeScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.divInt_one, ``Peanlib.RatSignedNormalizeScope.divInt_one), (``Rat.intCast_eq_divInt, ``Peanlib.RatSignedNormalizeScope.intCast_eq_divInt), (``Rat.divInt_one_one, ``Peanlib.RatSignedNormalizeScope.divInt_one_one), (``Rat.neg_def, ``Peanlib.RatSignedNormalizeScope.neg_def)]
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
