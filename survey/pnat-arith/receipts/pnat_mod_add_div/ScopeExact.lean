import ArithmeticBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatArithmeticScope
open Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge

theorem mod_add_div (m k : PNat) : (pmod m k).val + k.val * pdiv m k = m.val := Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k)

theorem div_add_mod (m k : PNat) : k.val * pdiv m k + (pmod m k).val = m.val := (Nat.add_comm _ _).trans (Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k))

theorem mod_add_div_right (m k : PNat) : (pmod m k).val + pdiv m k * k.val = m.val := (congrArg ((pmod m k).val + ·) (Nat.mul_comm _ _)).trans (Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k))

theorem div_add_mod_right (m k : PNat) : pdiv m k * k.val + (pmod m k).val = m.val := (congrArg (· + (pmod m k).val) (Nat.mul_comm _ _)).trans ((Nat.add_comm _ _).trans (Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k)))

end Peanlib.PNatArithmeticScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.mod_add_div, ``Peanlib.PNatArithmeticScope.mod_add_div), (``PNat.div_add_mod, ``Peanlib.PNatArithmeticScope.div_add_mod), (``PNat.mod_add_div', ``Peanlib.PNatArithmeticScope.mod_add_div_right), (``PNat.div_add_mod', ``Peanlib.PNatArithmeticScope.div_add_mod_right)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
