import BitVecScalarSupport
import Mathlib.Data.Int.Lemmas
import BitVecModReplay_f0dff2d15d3ce271
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
theorem bv_auto_bitvec_tofin_nsmul : ∀ (w n:Nat) (x:BitVec w), (cleanBVNSMul w n x).toFin=cleanFinNSMul w n x.toFin := by
  exact bvNSMulCF Replay_bvmod_auto_f0dff2d15d3ce271.exportedNegative

theorem bv_auto_bitvec_tofin_pow : ∀ (w:Nat) (x:BitVec w) (n:Nat), (cleanBVPow w x n).toFin=cleanFinPow w n x.toFin := by
  exact bvPowCF Replay_bvmod_auto_f0dff2d15d3ce271.exportedNegative
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``BitVec.toFin_nsmul
  let t ← getConstInfo ``Peanlib.SignedBits.bv_auto_bitvec_tofin_nsmul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: BitVec.toFin_nsmul"
  let ax ← collectAxioms ``Peanlib.SignedBits.bv_auto_bitvec_tofin_nsmul
  unless ax.isEmpty do throwError "Axioms in BitVec.toFin_nsmul: {ax}"
  logInfo "exact zero-axiom: BitVec.toFin_nsmul"
  let s ← getConstInfo ``BitVec.toFin_pow
  let t ← getConstInfo ``Peanlib.SignedBits.bv_auto_bitvec_tofin_pow
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: BitVec.toFin_pow"
  let ax ← collectAxioms ``Peanlib.SignedBits.bv_auto_bitvec_tofin_pow
  unless ax.isEmpty do throwError "Axioms in BitVec.toFin_pow: {ax}"
  logInfo "exact zero-axiom: BitVec.toFin_pow"
