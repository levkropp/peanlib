import RatCoreBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatCoreScope
open Peanlib.RatCoreBridge

theorem zero_of_num_zero : ∀ {q : Rat} (hq : q.num=0), q=rzero := by
  intro q hq
  exact
    by
      have e := (absEqZero (a := q.num)).mpr hq
      have c := reducedRealize q.num.natAbs q.den q.reduced
      exact zeroOfAbsDen e (Replay.arithmetic q.den (Eq.mp (congrArg (fun x => coprimeR x q.den) e) c))

theorem zero_iff_num_zero : ∀ {q : Rat}, q=rzero ↔ q.num=0 := by
  intro q
  exact
    by
      constructor
      · exact congrArg Rat.num
      · intro hq
        have e := (absEqZero (a := q.num)).mpr hq
        exact zeroOfAbsDen e (Replay.arithmetic q.den (Eq.mp (congrArg (fun x => coprimeR x q.den) e) (reducedRealize _ _ q.reduced)))

theorem num_ne_zero : ∀ {q : Rat}, q.num ≠ 0 ↔ q ≠ rzero := by
  intro q
  exact
    by
      constructor
      · intro h e; exact h (congrArg Rat.num e)
      · intro h hq
        have e := (absEqZero (a := q.num)).mpr hq
        exact h (zeroOfAbsDen e (Replay.arithmetic q.den (Eq.mp (congrArg (fun x => coprimeR x q.den) e) (reducedRealize _ _ q.reduced))))

theorem mk_zero : ∀ (d : Nat) (h : d ≠ 0) (w : Nat.Coprime (Int.natAbs 0) d), Rat.mk' 0 d h w = rzero := by
  intro d h w
  exact
    ratFields rfl (Replay.arithmetic d (reducedRealize 0 d w))

theorem nn_num_ne_zero : ∀ {q : NNQ}, nnnum q ≠ 0 ↔ q ≠ nnzero := by
  intro q
  exact
    by
      constructor
      · intro h e; exact h (congrArg nnnum e)
      · intro h e
        exact h (nnZeroOfAbsDen e (Replay.arithmetic (nnden q) (Eq.mp (congrArg (fun x => coprimeR x (nnden q)) e) (reducedRealize _ _ q.val.reduced))))

theorem nn_coe_eq_zero : ∀ {q : NNQ}, q.val = rzero ↔ q=nnzero := by
  intro q
  exact
    by
      constructor
      · intro h
        have e : nnnum q=0 := congrArg (fun x : Rat => x.num.natAbs) h
        exact nnZeroOfAbsDen e (Replay.arithmetic (nnden q) (Eq.mp (congrArg (fun x => coprimeR x (nnden q)) e) (reducedRealize _ _ q.val.reduced)))
      · exact congrArg Subtype.val

theorem nn_coe_ne_zero : ∀ {q : NNQ}, q.val ≠ rzero ↔ q≠nnzero := by
  intro q
  exact
    by
      constructor
      · intro h e; exact h (congrArg Subtype.val e)
      · intro h e
        have x : nnnum q=0 := congrArg (fun x : Rat => x.num.natAbs) e
        exact h (nnZeroOfAbsDen x (Replay.arithmetic (nnden q) (Eq.mp (congrArg (fun z => coprimeR z (nnden q)) x) (reducedRealize _ _ q.val.reduced))))

end Peanlib.RatCoreScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.zero_of_num_zero, ``Peanlib.RatCoreScope.zero_of_num_zero), (``Rat.zero_iff_num_zero, ``Peanlib.RatCoreScope.zero_iff_num_zero), (``Rat.num_ne_zero, ``Peanlib.RatCoreScope.num_ne_zero), (``Rat.mk'_zero, ``Peanlib.RatCoreScope.mk_zero), (``NNRat.num_ne_zero, ``Peanlib.RatCoreScope.nn_num_ne_zero), (``NNRat.coe_eq_zero, ``Peanlib.RatCoreScope.nn_coe_eq_zero), (``NNRat.coe_ne_zero, ``Peanlib.RatCoreScope.nn_coe_ne_zero)]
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
