import IntGcdSupport
import IntModEqFinalReplay_mod_eq_iff_remainders
import IntModEqFinalReplay_lcm_of_coprime
import ModeqReplay_66b9e12ed291658a
import ModeqReplay_8c41087a147d475c
import GcdIntReplay_3df982177d5d46d1
import Lean.Util.CollectAxioms
namespace Peanlib.IntModEqFinalPort
open Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.SignedMagnitude Peanlib.Compare
theorem modEq_and_modEq_iff_modEq_mul {a b m n:Int} (hmn:Nat.gcd m.natAbs n.natAbs=1) : (Int.ModEq m a b ∧ Int.ModEq n a b) ↔ Int.ModEq (m*n) a b :=
  by
    let A:=(encode a).pos+(encode b).neg
    let B:=(encode a).neg+(encode b).pos
    let l:=Nat.lcm m.natAbs n.natAbs
    have hk := IntModEqFinalReplay_lcm_of_coprime.exportedNegative m.natAbs n.natAbs ((nCoprimeIff _ _).mpr hmn)
    have L:m.natAbs*n.natAbs=l:=(nLcmIff _ _ _).mp hk
    have H := Replay_gcdint_auto_3df982177d5d46d1.exportedNegative m.natAbs n.natAbs A B l ((nLcmIff _ _ _).mpr rfl)
    have K:(Int.ModEq m a b ∧ Int.ModEq n a b)↔Int.ModEq (Int.ofNat l) a b := (stableIffBridge (signedModPairCF m n a b) (modMagnitudeCF (Int.ofNat l) a b) (fun h=> ⟨stableModEq m a b (fun k=>h (fun p=>k p.1)),stableModEq n a b (fun k=>h (fun p=>k p.2))⟩) (stableModEq (Int.ofNat l) a b)).mp H
    have R:=modMagnitudeCF (m*n) a b
    rw [natAbsMulCF,L] at R
    exact K.trans ((modMagnitudeCF (Int.ofNat l) a b).symm.trans R)
end Peanlib.IntModEqFinalPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_and_modEq_iff_modEq_mul
  let t ← getConstInfo ``Peanlib.IntModEqFinalPort.modEq_and_modEq_iff_modEq_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.modEq_and_modEq_iff_modEq_mul"
  let ax ← collectAxioms ``Peanlib.IntModEqFinalPort.modEq_and_modEq_iff_modEq_mul
  unless ax.isEmpty do throwError "Axioms in Int.modEq_and_modEq_iff_modEq_mul: {ax}"
  logInfo "exact zero-axiom: Int.modEq_and_modEq_iff_modEq_mul"
