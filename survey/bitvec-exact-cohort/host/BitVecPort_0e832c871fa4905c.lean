import BitVecScalarSupport
import Mathlib.Data.Int.Lemmas
import BitVecModReplay_0e832c871fa4905c
import BitVecModReplay_f0dff2d15d3ce271
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
theorem bv_auto_bitvec_tofin_zsmul : ∀ (w:Nat) (z:Int) (x:BitVec w), (cleanBVZSMul w z x).toFin=cleanFinZSMul w z x.toFin := by
  exact bvZSMulCF Replay_bvmod_auto_f0dff2d15d3ce271.exportedNegative Replay_bvmod_auto_0e832c871fa4905c.exportedNegative Replay_divext_auto_8023228f2c6e6f69.exportedNegative
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``BitVec.toFin_zsmul
  let t ← getConstInfo ``Peanlib.SignedBits.bv_auto_bitvec_tofin_zsmul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: BitVec.toFin_zsmul"
  let ax ← collectAxioms ``Peanlib.SignedBits.bv_auto_bitvec_tofin_zsmul
  unless ax.isEmpty do throwError "Axioms in BitVec.toFin_zsmul: {ax}"
  logInfo "exact zero-axiom: BitVec.toFin_zsmul"
