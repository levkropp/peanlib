import ArithmeticBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatArithmeticScope
open Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge

theorem add_sub_of_lt {a b : PNat} : a.val < b.val → padd a (psub b a) = b := fun h => Subtype.ext (Replay.arithmetic a.val b.val (psub b a).val h (subRealize b a))

theorem sub_add_of_lt {a b : PNat} (h : b.val < a.val) : padd (psub a b) b = a := Subtype.ext ((Nat.add_comm _ _).trans (Replay.arithmetic b.val a.val (psub a b).val h (subRealize a b)))

end Peanlib.PNatArithmeticScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.add_sub_of_lt, ``Peanlib.PNatArithmeticScope.add_sub_of_lt), (``PNat.sub_add_of_lt, ``Peanlib.PNatArithmeticScope.sub_add_of_lt)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
