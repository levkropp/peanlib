import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem gcd_eq_left_iff_dvd {m n : PNat} : pgcd m n = m ↔ pdvd m n := by
  have h := Replay.arithmetic m.val n.val (pgcd m n).val (greal m n)
  exact ⟨fun e => fromNDvd (h.mp (congrArg PNat.val e)), fun d => Subtype.ext (h.mpr (toNDvd d))⟩

theorem gcd_eq_right_iff_dvd {m n : PNat} : pgcd n m = m ↔ pdvd m n := by
  have h := Replay.arithmetic m.val n.val (pgcd n m).val (flipG (greal n m))
  exact ⟨fun e => fromNDvd (h.mp (congrArg PNat.val e)), fun d => Subtype.ext (h.mpr (toNDvd d))⟩

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.gcd_eq_left_iff_dvd, ``Peanlib.PNatGcdScope.gcd_eq_left_iff_dvd), (``PNat.gcd_eq_right_iff_dvd, ``Peanlib.PNatGcdScope.gcd_eq_right_iff_dvd)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
