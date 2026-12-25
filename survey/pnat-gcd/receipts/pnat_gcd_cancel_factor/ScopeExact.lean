import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem gcd_mul_left_cancel (m : PNat) {n k : PNat} : pco k n → pgcd (pmul k m) n = pgcd m n := by
  intro h
  have g₂ : grel n.val (m.val*k.val) (pgcd (pmul k m) n).val := by
    rw [Nat.mul_comm m.val k.val]
    exact flipG (greal (pmul k m) n)
  exact Subtype.ext (Replay.arithmetic n.val m.val k.val (pgcd m n).val (pgcd (pmul k m) n).val (flipC ((creal k n).mpr h)) (flipG (greal m n)) g₂).symm

theorem gcd_mul_right_cancel (m : PNat) {n k : PNat} : pco k n → pgcd (pmul m k) n = pgcd m n := fun h => Subtype.ext (Replay.arithmetic n.val m.val k.val (pgcd m n).val (pgcd (pmul m k) n).val (flipC ((creal k n).mpr h)) (flipG (greal m n)) (flipG (greal (pmul m k) n))).symm

theorem gcd_mul_left_cancel_right (m : PNat) {n k : PNat} : pco k m → pgcd m (pmul k n) = pgcd m n := by
  intro h
  have g₂ : grel m.val (n.val*k.val) (pgcd m (pmul k n)).val := by
    rw [Nat.mul_comm n.val k.val]
    exact greal m (pmul k n)
  exact Subtype.ext (Replay.arithmetic m.val n.val k.val (pgcd m n).val (pgcd m (pmul k n)).val (flipC ((creal k m).mpr h)) (greal m n) g₂).symm

theorem gcd_mul_right_cancel_right (m : PNat) {n k : PNat} : pco k m → pgcd m (pmul n k) = pgcd m n := fun h => Subtype.ext (Replay.arithmetic m.val n.val k.val (pgcd m n).val (pgcd m (pmul n k)).val (flipC ((creal k m).mpr h)) (greal m n) (greal m (pmul n k))).symm

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.Coprime.gcd_mul_left_cancel, ``Peanlib.PNatGcdScope.gcd_mul_left_cancel), (``PNat.Coprime.gcd_mul_right_cancel, ``Peanlib.PNatGcdScope.gcd_mul_right_cancel), (``PNat.Coprime.gcd_mul_left_cancel_right, ``Peanlib.PNatGcdScope.gcd_mul_left_cancel_right), (``PNat.Coprime.gcd_mul_right_cancel_right, ``Peanlib.PNatGcdScope.gcd_mul_right_cancel_right)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
