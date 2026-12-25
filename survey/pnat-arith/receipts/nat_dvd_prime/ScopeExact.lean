import ArithmeticBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatArithmeticScope
open Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge

theorem dvd_prime {p m : PNat} (pp : pPrime p) : pdvd m p ↔ m = Nat.succPNat 0 ∨ m = p := by
  have h := Replay.arithmetic p.val m.val ((primeRealize p.val).mpr pp)
  constructor
  · intro d
    by_cases e : m.val = 1
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext (h.mp (toNDvd d) e))
  · intro d
    apply fromNDvd (h.mpr ?_)
    intro ne
    exact d.elim (fun e => False.elim (ne (congrArg PNat.val e))) (congrArg PNat.val)

end Peanlib.PNatArithmeticScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.dvd_prime, ``Peanlib.PNatArithmeticScope.dvd_prime)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
