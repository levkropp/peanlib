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
import AbsDivUniqueSupport
import AbsDivReplay_fb2cc4619171bb82
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem absdiv_auto_int_emod_lt_abs : ∀ (a n:Int), n≠0 → a%n<iabs n := by
  intro a n hn
  rw [iabsMagnitude]
  let m:=n.natAbs
  have hm:0<m:=nonzeroMagnitude n hn
  cases a with
  | ofNat a =>
    let r:=a%m
    let t:=m-(r+1)
    have E:r.succ+t=m:=Peanlib.Compare.addSub (Nat.mod_lt a hm)
    have H : r<r.succ+t := by
      apply Decidable.byContradiction
      intro no
      exact Replay_absdiv_auto_fb2cc4619171bb82.exportedNegative r t (fun h _=>no ((negLeIff _ _).mp h))
    exact intNatLt.mpr ((congrArg (fun u=>r<u) E).mp H)
  | negSucc a =>
    let r:=a%m
    let t:=m-(r+1)
    have E:r.succ+t=m := Peanlib.Compare.addSub (Nat.mod_lt a hm)
    have H : t<r.succ+t := by
      apply Decidable.byContradiction
      intro no
      exact Replay_absdiv_auto_fb2cc4619171bb82.exportedNegative r t (fun _ h=>no ((negLeIff _ _).mp h))
    change Int.subNatNat m (r+1)<(m:Int)
    rw [negRemAsNat a m hm]
    exact intNatLt.mpr ((congrArg (fun u=>t<u) E).mp H)
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.emod_lt_abs
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdiv_auto_int_emod_lt_abs
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.emod_lt_abs"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdiv_auto_int_emod_lt_abs
  unless ax.isEmpty do throwError "Axioms in Int.emod_lt_abs: {ax}"
  logInfo "exact zero-axiom: Int.emod_lt_abs"
