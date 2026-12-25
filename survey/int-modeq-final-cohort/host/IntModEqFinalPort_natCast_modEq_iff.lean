import IntGcdSupport
import IntModEqFinalReplay_mod_eq_iff_remainders
import IntModEqFinalReplay_lcm_of_coprime
import ModeqReplay_66b9e12ed291658a
import ModeqReplay_8c41087a147d475c
import GcdIntReplay_3df982177d5d46d1
import Lean.Util.CollectAxioms
namespace Peanlib.IntModEqFinalPort
open Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.SignedMagnitude Peanlib.Compare
theorem natCast_modEq_iff {a b n:Nat} : Int.ModEq (Int.ofNat n) (Int.ofNat a) (Int.ofNat b) ↔ Nat.ModEq n a b :=
  by
    let P:Prop := ¬∀ u:Nat, (¬∀ v:Nat,a+n*u=b+n*v→False)→False
    have H:=IntModEqFinalReplay_mod_eq_iff_remainders.exportedNegative n a b (a%n) (b%n) ((nmodIff a n (a%n)).mpr rfl) ((nmodIff b n (b%n)).mpr rfl)
    have E:P↔a%n=b%n:=(nBiIff (Iff.rfl : P↔P) (Iff.rfl : (a%n=b%n)↔(a%n=b%n))).mp H
    have F:=modMagnitudeCF (Int.ofNat n) (Int.ofNat a) (Int.ofNat b)
    change (¬∀ u:Nat,(¬∀ v:Nat,(a+0)+n*u=(0+b)+n*v→False)→False) ↔ Int.ModEq (Int.ofNat n) (Int.ofNat a) (Int.ofNat b) at F
    rw [Nat.add_zero,Nat.zero_add] at F
    exact F.symm.trans E
end Peanlib.IntModEqFinalPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natCast_modEq_iff
  let t ← getConstInfo ``Peanlib.IntModEqFinalPort.natCast_modEq_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natCast_modEq_iff"
  let ax ← collectAxioms ``Peanlib.IntModEqFinalPort.natCast_modEq_iff
  unless ax.isEmpty do throwError "Axioms in Int.natCast_modEq_iff: {ax}"
  logInfo "exact zero-axiom: Int.natCast_modEq_iff"
