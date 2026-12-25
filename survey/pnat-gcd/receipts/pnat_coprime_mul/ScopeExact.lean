import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem coprime_mul {k m n : PNat} : pco m k → pco n k → pco (pmul m n) k := fun mco nco => (creal (pmul m n) k).mp (Replay.arithmetic m.val n.val k.val ((creal m k).mpr mco) ((creal n k).mpr nco))

theorem coprime_mul_right {k m n : PNat} : pco k m → pco k n → pco k (pmul m n) := fun mco nco => (creal k (pmul m n)).mp (flipC (Replay.arithmetic m.val n.val k.val (flipC ((creal k m).mpr mco)) (flipC ((creal k n).mpr nco))))

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.Coprime.mul, ``Peanlib.PNatGcdScope.coprime_mul), (``PNat.Coprime.mul_right, ``Peanlib.PNatGcdScope.coprime_mul_right)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
