import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.NatAbs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Int.AbsoluteValue
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Parity
import IntGcdMoreSupport
import GcdMoreReplay_d0ef47a60487611d
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
theorem gcdmore_auto_int_gcd_emod : ∀ (x n:Int), Int.gcd (x%n) n=Int.gcd x n := by
  intro x n
  exact Replay_gcdmore_auto_d0ef47a60487611d.exportedNegative x.natAbs (x%n).natAbs n.natAbs (Int.gcd (x%n) n) (Int.gcd x n)
    ((nGcdIff _ _ _).mpr rfl) ((nGcdIff _ _ _).mpr rfl) (fun d hd=>by
      have D:(d:Int)∣n := (dvdMagnitudeCF _ _).mpr ((nDvdIff _ _).mp hd)
      have H:d∣(x%n).natAbs ↔ d∣x.natAbs :=
        (dvdMagnitudeCF (d:Int) (x%n)).symm.trans ((commonDvdCF (d:Int) n x D).trans (dvdMagnitudeCF (d:Int) x))
      exact (nBiIff (nDvdIff _ _) (nDvdIff _ _)).mpr H)
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_emod
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdmore_auto_int_gcd_emod
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.gcd_emod"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdmore_auto_int_gcd_emod
  unless ax.isEmpty do throwError "Axioms in Int.gcd_emod: {ax}"
  logInfo "exact zero-axiom: Int.gcd_emod"
