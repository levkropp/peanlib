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
import IntGcdSupport
import GcdIntReplay_3df982177d5d46d1
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
theorem gcdint_auto_int_modeq_and_modeq_iff_modeq_lcm : ∀ (a b m n:Int), Int.ModEq m a b ∧ Int.ModEq n a b ↔ Int.ModEq (Int.lcm m n:Int) a b := by
  intro a b m n
  let A:=(encode a).pos+(encode b).neg
  let B:=(encode a).neg+(encode b).pos
  let l:=Nat.lcm m.natAbs n.natAbs
  have H := Replay_gcdint_auto_3df982177d5d46d1.exportedNegative m.natAbs n.natAbs A B l ((nLcmIff _ _ _).mpr rfl)
  exact (stableIffBridge (signedModPairCF m n a b)
    (modMagnitudeCF (Int.lcm m n:Int) a b)
    (fun h=> ⟨stableModEq m a b (fun k=>h (fun p=>k p.1)),stableModEq n a b (fun k=>h (fun p=>k p.2))⟩)
    (stableModEq (Int.lcm m n:Int) a b)).mp H
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_and_modEq_iff_modEq_lcm
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdint_auto_int_modeq_and_modeq_iff_modeq_lcm
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_and_modEq_iff_modEq_lcm"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdint_auto_int_modeq_and_modeq_iff_modeq_lcm
  unless ax.isEmpty do throwError "Axioms in Int.modEq_and_modEq_iff_modEq_lcm: {ax}"
  logInfo "exact zero-axiom: Int.modEq_and_modEq_iff_modEq_lcm"
