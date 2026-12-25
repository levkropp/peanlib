import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem factor_eq_gcd_left {a b m n : PNat} (cop : pco m n) (am : pdvd a m) (bn : pdvd b n) : a = pgcd (pmul a b) m := Subtype.ext (Replay.arithmetic a.val b.val m.val n.val (pgcd (pmul a b) m).val ((creal m n).mpr cop) (toNDvd am) (toNDvd bn) (flipG (greal (pmul a b) m)))

theorem factor_eq_gcd_right {a b m n : PNat} (cop : pco m n) (am : pdvd a m) (bn : pdvd b n) : a = pgcd (pmul b a) m := by
  have g : grel m.val (a.val*b.val) (pgcd (pmul b a) m).val := by
    rw [Nat.mul_comm a.val b.val]
    exact flipG (greal (pmul b a) m)
  exact Subtype.ext (Replay.arithmetic a.val b.val m.val n.val (pgcd (pmul b a) m).val ((creal m n).mpr cop) (toNDvd am) (toNDvd bn) g)

theorem factor_eq_gcd_left_right {a b m n : PNat} (cop : pco m n) (am : pdvd a m) (bn : pdvd b n) : a = pgcd m (pmul a b) := Subtype.ext (Replay.arithmetic a.val b.val m.val n.val (pgcd m (pmul a b)).val ((creal m n).mpr cop) (toNDvd am) (toNDvd bn) (greal m (pmul a b)))

theorem factor_eq_gcd_right_right {a b m n : PNat} (cop : pco m n) (am : pdvd a m) (bn : pdvd b n) : a = pgcd m (pmul b a) := by
  have g : grel m.val (a.val*b.val) (pgcd m (pmul b a)).val := by
    rw [Nat.mul_comm a.val b.val]
    exact greal m (pmul b a)
  exact Subtype.ext (Replay.arithmetic a.val b.val m.val n.val (pgcd m (pmul b a)).val ((creal m n).mpr cop) (toNDvd am) (toNDvd bn) g)

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.Coprime.factor_eq_gcd_left, ``Peanlib.PNatGcdScope.factor_eq_gcd_left), (``PNat.Coprime.factor_eq_gcd_right, ``Peanlib.PNatGcdScope.factor_eq_gcd_right), (``PNat.Coprime.factor_eq_gcd_left_right, ``Peanlib.PNatGcdScope.factor_eq_gcd_left_right), (``PNat.Coprime.factor_eq_gcd_right_right, ``Peanlib.PNatGcdScope.factor_eq_gcd_right_right)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
