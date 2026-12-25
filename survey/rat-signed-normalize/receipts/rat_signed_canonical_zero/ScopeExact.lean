import RatSignedNormalizeBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatSignedNormalizeScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge

theorem divInt_eq_zero : ∀ {a b : Int} (b0 : b≠0), divSigned a b=rzero ↔ a=0 := by
  intro a b b0
  exact
    by
      constructor
      · intro e
        apply natAbsZero
        have s := divAbsScale a b b0
        have k : (divSigned a b).num.natAbs=0 := congrArg (fun z : Rat => z.num.natAbs) e
        exact s.2.1.symm.trans ((congrArg (Nat.gcd a.natAbs b.natAbs * ·) k).trans (Nat.mul_zero _))
      · intro e
        have s := divAbsScale a b b0
        have h := Replay.arithmetic a.natAbs (Nat.gcd a.natAbs b.natAbs) (divSigned a b).num.natAbs (divSigned a b).den s.1 s.2.1 (reducedRealize _ _ (divSigned a b).reduced) ((absEqZero (a := a)).mpr e)
        exact zeroOfAbsDen h.1 h.2

theorem divInt_ne_zero : ∀ {a b : Int} (b0 : b≠0), divSigned a b≠rzero ↔ a≠0 := by
  intro a b b0
  exact
    by
      constructor
      · intro h e
        apply h
        have s := divAbsScale a b b0
        have h := Replay.arithmetic a.natAbs (Nat.gcd a.natAbs b.natAbs) (divSigned a b).num.natAbs (divSigned a b).den s.1 s.2.1 (reducedRealize _ _ (divSigned a b).reduced) ((absEqZero (a := a)).mpr e)
        exact zeroOfAbsDen h.1 h.2
      · intro h e
        apply h
        apply natAbsZero
        have s := divAbsScale a b b0
        have k : (divSigned a b).num.natAbs=0 := congrArg (fun z : Rat => z.num.natAbs) e
        exact s.2.1.symm.trans ((congrArg (Nat.gcd a.natAbs b.natAbs * ·) k).trans (Nat.mul_zero _))

theorem mk_num_ne_zero_of_ne_zero : ∀ {q : Rat} {n d : Int} (hq : q≠rzero) (hqnd : q=divSigned n d), n≠0 := by
  intro q n d hq hqnd
  exact
    by
      intro e
      apply hq
      apply hqnd.trans
      by_cases hd : d=0
      · subst d; exact divZero n
      · have s := divAbsScale n d hd
        have h := Replay.arithmetic n.natAbs (Nat.gcd n.natAbs d.natAbs) (divSigned n d).num.natAbs (divSigned n d).den s.1 s.2.1 (reducedRealize _ _ (divSigned n d).reduced) ((absEqZero (a := n)).mpr e)
        exact zeroOfAbsDen h.1 h.2

end Peanlib.RatSignedNormalizeScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.divInt_eq_zero, ``Peanlib.RatSignedNormalizeScope.divInt_eq_zero), (``Rat.divInt_ne_zero, ``Peanlib.RatSignedNormalizeScope.divInt_ne_zero), (``Rat.mk_num_ne_zero_of_ne_zero, ``Peanlib.RatSignedNormalizeScope.mk_num_ne_zero_of_ne_zero)]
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
