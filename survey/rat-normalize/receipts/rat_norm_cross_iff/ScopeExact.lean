import RatNormalizeBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatNormalizeScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge

theorem divNat_inj : ∀ {n1 n2 d1 d2 : Nat} (h1 : d1≠0) (h2 : d2≠0), nnDivNat n1 d1=nnDivNat n2 d2 ↔ n1*d2=n2*d1 := by
  intro n1 n2 d1 d2 h1 h2
  exact
    by
      let x := nnDivNat n1 d1
      let y := nnDivNat n2 d2
      have hx := nnDivScale n1 d1 h1
      have hy := nnDivScale n2 d2 h2
      have hh := Replay.arithmetic n1 d1 n2 d2 (Nat.gcd n1 d1) (Nat.gcd n2 d2) (nnnum x) (nnden x) (nnnum y) (nnden y) hx.1 hy.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2 (reducedRealize _ _ x.val.reduced) (reducedRealize _ _ y.val.reduced) (denPos x.val) (denPos y.val)
      exact ⟨fun e => hh.mpr ⟨congrArg nnnum e,congrArg nnden e⟩,fun e => nnFields (hh.mp e).1 (hh.mp e).2⟩

theorem num_divNat_den : ∀ (q : NNQ), nnDivNat (nnnum q) (nnden q)=q := by
  intro q
  exact
    by
      let x := nnDivNat (nnnum q) (nnden q)
      let y := q
      have hx := nnDivScale (nnnum q) (nnden q) q.val.den_nz
      have hh := Replay.arithmetic (nnnum q) (nnden q) (nnnum q) (nnden q) (Nat.gcd (nnnum q) (nnden q)) 1 (nnnum x) (nnden x) (nnnum y) (nnden y) hx.1 (Nat.succ_pos 0) hx.2.1 hx.2.2 (Nat.one_mul _) (Nat.one_mul _) (reducedRealize _ _ x.val.reduced) (reducedRealize _ _ y.val.reduced) (denPos x.val) (denPos y.val)
      exact nnFields (hh.mp rfl).1 (hh.mp rfl).2

theorem natCast_eq_divNat : ∀ (n : Nat), nnNat n=nnDivNat n 1 := by
  intro n
  exact
    by
      let x := nnNat n
      let y := nnDivNat n 1
      have hy := nnDivScale n 1 (fun e => Nat.noConfusion e)
      have hh := Replay.arithmetic n 1 n 1 1 (Nat.gcd n 1) (nnnum x) (nnden x) (nnnum y) (nnden y) (Nat.succ_pos 0) hy.1 (Nat.one_mul _) (Nat.one_mul _) hy.2.1 hy.2.2 (reducedRealize _ _ x.val.reduced) (reducedRealize _ _ y.val.reduced) (denPos x.val) (denPos y.val)
      exact nnFields (hh.mp rfl).1 (hh.mp rfl).2

theorem divNat_mul_left : ∀ {a : Nat} (ha : a≠0) (n d : Nat), nnDivNat (a*n) (a*d)=nnDivNat n d := by
  intro a ha n d
  exact
    by
      by_cases hd : d=0
      · subst d; rw [Nat.mul_zero]; exact (nnDivZero (a*n)).trans (nnDivZero n).symm
      · have hm : a*d ≠ 0 := fun e => Nat.not_lt_zero _ (e ▸ Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hd))
        let x := nnDivNat (a*n) (a*d)
        let y := nnDivNat n d
        have hx := nnDivScale (a*n) (a*d) hm
        have hy := nnDivScale n d hd
        have hh := Replay.arithmetic (a*n) (a*d) n d (Nat.gcd (a*n) (a*d)) (Nat.gcd n d) (nnnum x) (nnden x) (nnnum y) (nnden y) hx.1 hy.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2 (reducedRealize _ _ x.val.reduced) (reducedRealize _ _ y.val.reduced) (denPos x.val) (denPos y.val)
        have eq : (a*n)*d=n*(a*d) := (congrArg (· * d) (Nat.mul_comm a n)).trans (Peanlib.Compare.mulAssoc _ _ _)
        exact nnFields (hh.mp eq).1 (hh.mp eq).2

theorem divNat_mul_right : ∀ {a : Nat} (ha : a≠0) (n d : Nat), nnDivNat (n*a) (d*a)=nnDivNat n d := by
  intro a ha n d
  exact
    by
      by_cases hd : d=0
      · subst d; rw [Nat.zero_mul]; exact (nnDivZero (n*a)).trans (nnDivZero n).symm
      · have hm : d*a ≠ 0 := fun e => Nat.not_lt_zero _ (e ▸ Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero ha))
        let x := nnDivNat (n*a) (d*a)
        let y := nnDivNat n d
        have hx := nnDivScale (n*a) (d*a) hm
        have hy := nnDivScale n d hd
        have hh := Replay.arithmetic (n*a) (d*a) n d (Nat.gcd (n*a) (d*a)) (Nat.gcd n d) (nnnum x) (nnden x) (nnnum y) (nnden y) hx.1 hy.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2 (reducedRealize _ _ x.val.reduced) (reducedRealize _ _ y.val.reduced) (denPos x.val) (denPos y.val)
        have eq : (n*a)*d=n*(d*a) := (Peanlib.Compare.mulAssoc _ _ _).trans (congrArg (n * ·) (Nat.mul_comm a d))
        exact nnFields (hh.mp eq).1 (hh.mp eq).2

end Peanlib.RatNormalizeScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``NNRat.divNat_inj, ``Peanlib.RatNormalizeScope.divNat_inj), (``NNRat.num_divNat_den, ``Peanlib.RatNormalizeScope.num_divNat_den), (``NNRat.natCast_eq_divNat, ``Peanlib.RatNormalizeScope.natCast_eq_divNat), (``NNRat.divNat_mul_left, ``Peanlib.RatNormalizeScope.divNat_mul_left), (``NNRat.divNat_mul_right, ``Peanlib.RatNormalizeScope.divNat_mul_right)]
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
