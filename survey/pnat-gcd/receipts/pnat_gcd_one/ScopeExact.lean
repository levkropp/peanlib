import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem one_gcd {n : PNat} : pgcd (Nat.succPNat 0) n = Nat.succPNat 0 := Subtype.ext (Replay.arithmetic n.val (pgcd (Nat.succPNat 0) n).val (greal (Nat.succPNat 0) n))

theorem gcd_one {n : PNat} : pgcd n (Nat.succPNat 0) = Nat.succPNat 0 := Subtype.ext (Replay.arithmetic n.val (pgcd n (Nat.succPNat 0)).val (flipG (greal n (Nat.succPNat 0))))

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.one_gcd, ``Peanlib.PNatGcdScope.one_gcd), (``PNat.gcd_one, ``Peanlib.PNatGcdScope.gcd_one)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
