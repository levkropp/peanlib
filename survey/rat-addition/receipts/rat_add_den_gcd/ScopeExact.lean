import RatAdditionBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatAdditionScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatProductBridge Peanlib.RatAdditionBridge

theorem add_num_den : ∀ (q r : Rat), radd Replay.arithmetic q r=divSigned (Int.add (Int.mul q.num (Int.ofNat r.den)) (Int.mul (Int.ofNat q.den) r.num)) (Int.mul (Int.ofNat q.den) (Int.ofNat r.den)) := by
  intro q r
  exact
    addFormula Replay.arithmetic q r

theorem add_num_den_cross : ∀ (q r : Rat), Int.mul (Int.mul (radd Replay.arithmetic q r).num (Int.ofNat q.den)) (Int.ofNat r.den)=Int.mul (rawNum q r) (Int.ofNat (radd Replay.arithmetic q r).den) := by
  intro q r
  exact
    addCross Replay.arithmetic q r

theorem add_den_dvd_lcm : ∀ (q1 q2 : Rat), (radd Replay.arithmetic q1 q2).den ∣ Nat.lcm q1.den q2.den := by
  intro q1 q2
  exact
    addDenDvdLcm Replay.arithmetic q1 q2

theorem add_den_dvd : ∀ (q1 q2 : Rat), (radd Replay.arithmetic q1 q2).den ∣ q1.den*q2.den := by
  intro q1 q2
  exact
    addDenDvdRaw Replay.arithmetic q1 q2

theorem add_intCast_den : ∀ (q : Rat) (n : Int), (radd Replay.arithmetic q (rint n)).den=q.den := by
  intro q n
  exact
    addIntDen Replay.arithmetic q n

theorem intCast_add_den : ∀ (n : Int) (q : Rat), (radd Replay.arithmetic (rint n) q).den=q.den := by
  intro n q
  exact
    intAddDen Replay.arithmetic n q

theorem add_natCast_den : ∀ (q : Rat) (n : Nat), (radd Replay.arithmetic q (rnat n)).den=q.den := by
  intro q n
  exact
    addIntDen Replay.arithmetic q (Int.ofNat n)

theorem natCast_add_den : ∀ (n : Nat) (q : Rat), (radd Replay.arithmetic (rnat n) q).den=q.den := by
  intro n q
  exact
    intAddDen Replay.arithmetic (Int.ofNat n) q

theorem add_ofNat_den : ∀ (q : Rat) (n : Nat), (radd Replay.arithmetic q (rnat n)).den=q.den := by
  intro q n
  exact
    addIntDen Replay.arithmetic q (Int.ofNat n)

theorem ofNat_add_den : ∀ (n : Nat) (q : Rat), (radd Replay.arithmetic (rnat n) q).den=q.den := by
  intro n q
  exact
    intAddDen Replay.arithmetic (Int.ofNat n) q

theorem nn_add_def : ∀ (q r : NNQ), nnadd Replay.arithmetic q r=nnDivNat (nnnum q*nnden r+nnnum r*nnden q) (nnden q*nnden r) := by
  intro q r
  exact
    nnAddNorm Replay.arithmetic q r

theorem sub_den_dvd_lcm : ∀ (q1 q2 : Rat), (rsub Replay.arithmetic q1 q2).den ∣ Nat.lcm q1.den q2.den := by
  intro q1 q2
  exact
    subDenDvdLcm Replay.arithmetic q1 q2

theorem sub_den_dvd : ∀ (q1 q2 : Rat), (rsub Replay.arithmetic q1 q2).den ∣ q1.den*q2.den := by
  intro q1 q2
  exact
    subDenDvdRaw Replay.arithmetic q1 q2

theorem substr_num_den_cross : ∀ (q r : Rat), Int.mul (Int.mul (rsub Replay.arithmetic q r).num (Int.ofNat q.den)) (Int.ofNat r.den)=Int.mul (rawSubNum q r) (Int.ofNat (rsub Replay.arithmetic q r).den) := by
  intro q r
  exact
    subCross Replay.arithmetic q r

theorem sub_intCast_den : ∀ (q : Rat) (n : Int), (rsub Replay.arithmetic q (rint n)).den=q.den := by
  intro q n
  exact
    subIntDen Replay.arithmetic q n

theorem intCast_sub_den : ∀ (n : Int) (q : Rat), (rsub Replay.arithmetic (rint n) q).den=q.den := by
  intro n q
  exact
    intSubDen Replay.arithmetic n q

theorem sub_natCast_den : ∀ (q : Rat) (n : Nat), (rsub Replay.arithmetic q (rnat n)).den=q.den := by
  intro q n
  exact
    subIntDen Replay.arithmetic q (Int.ofNat n)

theorem natCast_sub_den : ∀ (n : Nat) (q : Rat), (rsub Replay.arithmetic (rnat n) q).den=q.den := by
  intro n q
  exact
    intSubDen Replay.arithmetic (Int.ofNat n) q

theorem sub_ofNat_den : ∀ (q : Rat) (n : Nat), (rsub Replay.arithmetic q (rnat n)).den=q.den := by
  intro q n
  exact
    subIntDen Replay.arithmetic q (Int.ofNat n)

theorem ofNat_sub_den : ∀ (n : Nat) (q : Rat), (rsub Replay.arithmetic (rnat n) q).den=q.den := by
  intro n q
  exact
    intSubDen Replay.arithmetic (Int.ofNat n) q

end Peanlib.RatAdditionScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.add_num_den, ``Peanlib.RatAdditionScope.add_num_den), (``Rat.add_num_den', ``Peanlib.RatAdditionScope.add_num_den_cross), (``Rat.add_den_dvd_lcm, ``Peanlib.RatAdditionScope.add_den_dvd_lcm), (``Rat.add_den_dvd, ``Peanlib.RatAdditionScope.add_den_dvd), (``Rat.add_intCast_den, ``Peanlib.RatAdditionScope.add_intCast_den), (``Rat.intCast_add_den, ``Peanlib.RatAdditionScope.intCast_add_den), (``Rat.add_natCast_den, ``Peanlib.RatAdditionScope.add_natCast_den), (``Rat.natCast_add_den, ``Peanlib.RatAdditionScope.natCast_add_den), (``Rat.add_ofNat_den, ``Peanlib.RatAdditionScope.add_ofNat_den), (``Rat.ofNat_add_den, ``Peanlib.RatAdditionScope.ofNat_add_den), (``NNRat.add_def, ``Peanlib.RatAdditionScope.nn_add_def), (``Rat.sub_den_dvd_lcm, ``Peanlib.RatAdditionScope.sub_den_dvd_lcm), (``Rat.sub_den_dvd, ``Peanlib.RatAdditionScope.sub_den_dvd), (``Rat.substr_num_den', ``Peanlib.RatAdditionScope.substr_num_den_cross), (``Rat.sub_intCast_den, ``Peanlib.RatAdditionScope.sub_intCast_den), (``Rat.intCast_sub_den, ``Peanlib.RatAdditionScope.intCast_sub_den), (``Rat.sub_natCast_den, ``Peanlib.RatAdditionScope.sub_natCast_den), (``Rat.natCast_sub_den, ``Peanlib.RatAdditionScope.natCast_sub_den), (``Rat.sub_ofNat_den, ``Peanlib.RatAdditionScope.sub_ofNat_den), (``Rat.ofNat_sub_den, ``Peanlib.RatAdditionScope.ofNat_sub_den)]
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
