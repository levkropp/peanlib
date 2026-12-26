import GaussianNormMulReplay
import GaussianNormMulSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.GaussianNormMul
open Peanlib.GaussianNorm Peanlib.SignedEncoding Peanlib.Compare
theorem productGraph (x y:G) : nPair (normCode (x*y)=normCode x*normCode y) (nle 1 (normCode y)→nle (normCode x) (normCode (x*y))) :=
  GaussianNormMulReplay.exportedNegative
    (reC x).pos (reC x).neg (imC x).pos (imC x).neg
    (reC y).pos (reC y).neg (imC y).pos (imC y).neg
    (reC (x*y)).pos (reC (x*y)).neg (imC (x*y)).pos (imC (x*y)).neg
    (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _)
    (reMulGraph x y) (imMulGraph x y)
theorem normProduct (x y:G) : (x*y).norm.natAbs=x.norm.natAbs*y.norm.natAbs := by
  have e : normCode (x*y)=normCode x*normCode y := Stable.take (fun k=>productGraph x y (fun h _=>k h))
  exact (normCodeEq (x*y)).symm.trans (e.trans (congrArg₂ (·*·) (normCodeEq x) (normCodeEq y)))
theorem normBound (x:G) {y:G} (h:y≠0) : x.norm.natAbs≤(x*y).norm.natAbs := by
  have e : nle (normCode x) (normCode (x*y)) := by
    intro k
    exact productGraph x y (fun _ f=>f ((nltIff 0 _).mpr (normCodePositive y h)) k)
  exact (normCodeEq x) ▸ (normCodeEq (x*y)) ▸ (nleIff _ _).mp e
end Peanlib.GaussianNormMul
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `GaussianInt.norm_le_norm_mul_left
  let proof := `Peanlib.GaussianNormMul.normBound
  let o ← getConstInfo source
  let p ← getConstInfo proof
  let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
  let ax ← collectAxioms proof
  unless ax.isEmpty do throwError "axioms {proof}: {ax}"
  logInfo m!"normalized exact zero-axiom {source} <- {proof}"
#print axioms Peanlib.GaussianNormMul.normProduct
