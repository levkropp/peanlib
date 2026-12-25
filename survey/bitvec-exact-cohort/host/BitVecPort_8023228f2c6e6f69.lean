import BitVecScalarSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
theorem bv_auto_bitvec_tofin_intcast : ∀ (w:Nat) (z:Int), (cleanBitVecCast w z).toFin=cleanFinCast w z := by
  exact finBvCastCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem bv_auto_bitvec_offin_intcast : ∀ (w:Nat) (z:Int), BitVec.ofFin (cleanFinCast w z)=cleanBitVecCast w z := by
  intro w z
  exact bvEqCF _ _ (finBvCastCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative w z).symm

theorem bv_auto_bitvec_tonat_injective : ∀ (w:Nat) (a b:BitVec w), a.toNat=b.toNat→a=b := by
  intro w a b h
  exact bvToNatInjectiveCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative h

theorem bv_auto_bitvec_tofin_injective : ∀ (w:Nat) (a b:BitVec w), a.toFin=b.toFin→a=b := by
  intro w a b h
  exact bvToFinInjectiveCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative h
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``BitVec.toFin_intCast
  let t ← getConstInfo ``Peanlib.SignedBits.bv_auto_bitvec_tofin_intcast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: BitVec.toFin_intCast"
  let ax ← collectAxioms ``Peanlib.SignedBits.bv_auto_bitvec_tofin_intcast
  unless ax.isEmpty do throwError "Axioms in BitVec.toFin_intCast: {ax}"
  logInfo "exact zero-axiom: BitVec.toFin_intCast"
  let s ← getConstInfo ``BitVec.ofFin_intCast
  let t ← getConstInfo ``Peanlib.SignedBits.bv_auto_bitvec_offin_intcast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: BitVec.ofFin_intCast"
  let ax ← collectAxioms ``Peanlib.SignedBits.bv_auto_bitvec_offin_intcast
  unless ax.isEmpty do throwError "Axioms in BitVec.ofFin_intCast: {ax}"
  logInfo "exact zero-axiom: BitVec.ofFin_intCast"
  let s ← getConstInfo ``BitVec.toNat_injective
  let t ← getConstInfo ``Peanlib.SignedBits.bv_auto_bitvec_tonat_injective
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: BitVec.toNat_injective"
  let ax ← collectAxioms ``Peanlib.SignedBits.bv_auto_bitvec_tonat_injective
  unless ax.isEmpty do throwError "Axioms in BitVec.toNat_injective: {ax}"
  logInfo "exact zero-axiom: BitVec.toNat_injective"
  let s ← getConstInfo ``BitVec.toFin_injective
  let t ← getConstInfo ``Peanlib.SignedBits.bv_auto_bitvec_tofin_injective
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: BitVec.toFin_injective"
  let ax ← collectAxioms ``Peanlib.SignedBits.bv_auto_bitvec_tofin_injective
  unless ax.isEmpty do throwError "Axioms in BitVec.toFin_injective: {ax}"
  logInfo "exact zero-axiom: BitVec.toFin_injective"
