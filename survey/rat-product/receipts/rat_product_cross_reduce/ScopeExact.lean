import RatProductBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatProductScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatProductBridge

theorem mul_eq_mkRat : ∀ (q r : Rat), rmul Replay.arithmetic q r=normSigned (Int.mul q.num r.num) (q.den*r.den) := by
  intro q r
  exact
    productNorm Replay.arithmetic q r

theorem mul_num : ∀ (q1 q2 : Rat), (rmul Replay.arithmetic q1 q2).num=zquot (Int.mul q1.num q2.num) (Nat.gcd (Int.mul q1.num q2.num).natAbs (q1.den*q2.den)) := by
  intro q1 q2
  exact
    productNumQuot Replay.arithmetic q1 q2

theorem mul_den : ∀ (q1 q2 : Rat), (rmul Replay.arithmetic q1 q2).den=(q1.den*q2.den)/Nat.gcd (Int.mul q1.num q2.num).natAbs (q1.den*q2.den) := by
  intro q1 q2
  exact
    productDenQuot Replay.arithmetic q1 q2

theorem den_mul_den_eq_den_mul_gcd : ∀ (q1 q2 : Rat), q1.den*q2.den=(rmul Replay.arithmetic q1 q2).den*Nat.gcd (Int.mul q1.num q2.num).natAbs (q1.den*q2.den) := by
  intro q1 q2
  exact
    productDenScale Replay.arithmetic q1 q2

theorem num_mul_num_eq_num_mul_gcd : ∀ (q1 q2 : Rat), Int.mul q1.num q2.num=Int.mul (rmul Replay.arithmetic q1 q2).num (Int.ofNat (Nat.gcd (Int.mul q1.num q2.num).natAbs (q1.den*q2.den))) := by
  intro q1 q2
  exact
    productNumScale Replay.arithmetic q1 q2

theorem mul_self_num : ∀ (q : Rat), (rmul Replay.arithmetic q q).num=Int.mul q.num q.num := by
  intro q
  exact
    by
      have h := productNumQuot Replay.arithmetic q q
      have e : Nat.gcd (Int.mul q.num q.num).natAbs (q.den*q.den)=1 := (productGcd Replay.arithmetic q q).symm.trans (congrArg₂ Nat.mul q.reduced q.reduced)
      exact h.trans ((congrArg (zquot (Int.mul q.num q.num)) e).trans (zquotOne _))

theorem mul_self_den : ∀ (q : Rat), (rmul Replay.arithmetic q q).den=q.den*q.den := by
  intro q
  exact
    by
      have h := productDenQuot Replay.arithmetic q q
      have e : Nat.gcd (Int.mul q.num q.num).natAbs (q.den*q.den)=1 := (productGcd Replay.arithmetic q q).symm.trans (congrArg₂ Nat.mul q.reduced q.reduced)
      exact h.trans ((congrArg ((q.den*q.den) / ·) e).trans (divOne _))

theorem mul_num_den : ∀ (q r : Rat), Int.mul (Int.mul (rmul Replay.arithmetic q r).num (Int.ofNat q.den)) (Int.ofNat r.den)=Int.mul (Int.mul q.num r.num) (Int.ofNat (rmul Replay.arithmetic q r).den) := by
  intro q r
  exact
    productCross Replay.arithmetic q r

theorem nn_mul_def : ∀ (q r : NNQ), nnmul Replay.arithmetic q r=nnDivNat (nnnum q*nnnum r) (nnden q*nnden r) := by
  intro q r
  exact
    nnProductNorm Replay.arithmetic q r

theorem nn_mul_num : ∀ (q1 q2 : NNQ), nnnum (nnmul Replay.arithmetic q1 q2)=(nnnum q1*nnnum q2)/Nat.gcd (nnnum q1*nnnum q2) (nnden q1*nnden q2) := by
  intro q1 q2
  exact
    nnProductNumQuot Replay.arithmetic q1 q2

theorem nn_mul_den : ∀ (q1 q2 : NNQ), nnden (nnmul Replay.arithmetic q1 q2)=(nnden q1*nnden q2)/Nat.gcd (nnnum q1*nnnum q2) (nnden q1*nnden q2) := by
  intro q1 q2
  exact
    nnProductDenQuot Replay.arithmetic q1 q2

theorem nn_den_mul_den_eq_den_mul_gcd : ∀ (q1 q2 : NNQ), nnden q1*nnden q2=nnden (nnmul Replay.arithmetic q1 q2)*Nat.gcd (nnnum q1*nnnum q2) (nnden q1*nnden q2) := by
  intro q1 q2
  exact
    nnProductDenScale Replay.arithmetic q1 q2

theorem nn_num_mul_num_eq_num_mul_gcd : ∀ (q1 q2 : NNQ), nnnum q1*nnnum q2=nnnum (nnmul Replay.arithmetic q1 q2)*Nat.gcd (nnnum q1*nnnum q2) (nnden q1*nnden q2) := by
  intro q1 q2
  exact
    nnProductNumScale Replay.arithmetic q1 q2

end Peanlib.RatProductScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.mul_eq_mkRat, ``Peanlib.RatProductScope.mul_eq_mkRat), (``Rat.mul_num, ``Peanlib.RatProductScope.mul_num), (``Rat.mul_den, ``Peanlib.RatProductScope.mul_den), (``Rat.den_mul_den_eq_den_mul_gcd, ``Peanlib.RatProductScope.den_mul_den_eq_den_mul_gcd), (``Rat.num_mul_num_eq_num_mul_gcd, ``Peanlib.RatProductScope.num_mul_num_eq_num_mul_gcd), (``Rat.mul_self_num, ``Peanlib.RatProductScope.mul_self_num), (``Rat.mul_self_den, ``Peanlib.RatProductScope.mul_self_den), (``Rat.mul_num_den', ``Peanlib.RatProductScope.mul_num_den), (``NNRat.mul_def, ``Peanlib.RatProductScope.nn_mul_def), (``NNRat.mul_num, ``Peanlib.RatProductScope.nn_mul_num), (``NNRat.mul_den, ``Peanlib.RatProductScope.nn_mul_den), (``NNRat.den_mul_den_eq_den_mul_gcd, ``Peanlib.RatProductScope.nn_den_mul_den_eq_den_mul_gcd), (``NNRat.num_mul_num_eq_num_mul_gcd, ``Peanlib.RatProductScope.nn_num_mul_num_eq_num_mul_gcd)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← withTransparency .all (isDefEq original.type saved.type) do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    let env ← getEnv
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? dest | throwError "proof missing"
    if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
    unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
    let assignment := Expr.letE `checked raw.type (mkConst dest) (.bvar 0) false
    let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
    IO.println s!"RAW_TYPE_DEPS {source} {(toJson rawDeps).compress}"
    logInfo m!"PA exact source type zero axioms: {source}"
