import IntDivExtSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.Compare
theorem divext_auto_int_ext_ediv_modeq_iff (n a b:Int) : a=b ↔ a/n=b/n ∧ Int.ModEq n a b := by
  by_cases hz:n=0
  · subst n
    let A:=(encode a).pos+(encode b).neg
    let B:=(encode a).neg+(encode b).pos
    have S := (recoverSplit 1 A B 0 0).mp (Replay_divext_auto_8023228f2c6e6f69.exportedNegative 1 A B 0 0
      ((negLeIff 1 1).mpr (Nat.le_refl 1)) ((negLeIff 1 1).mpr (Nat.le_refl 1)))
    have E : A=B ↔ a=b := eqBridge (encode a) (encode b) (decode_encode a) (decode_encode b)
    have H : a=b ↔ (A=B ∧ (0:Nat)=0) := E.symm.trans ((oneSplitEq A B).symm.trans S)
    rw [divZero a,divZero b]
    change a=b ↔ (0:Int)=0 ∧ a%0=b%0
    rw [remZero a 0 rfl,remZero b 0 rfl]
    exact H.trans ⟨fun h => ⟨rfl,E.mp h.1⟩,fun h => ⟨E.mpr h.2,rfl⟩⟩
  · let m:=n.natAbs
    obtain ⟨r,er,hr,_⟩ := remRep a n (nonzeroMagnitude n hz)
    obtain ⟨s,es,hs,_⟩ := remRep b n (nonzeroMagnitude n hz)
    let u:=positiveQuotCode n (a/n)
    let v:=positiveQuotCode n (b/n)
    let A:=u.pos+v.neg
    let B:=u.neg+v.pos
    have S := (recoverSplit m A B r s).mp (Replay_divext_auto_8023228f2c6e6f69.exportedNegative m A B r s
      ((negLeIff r.succ m).mpr hr) ((negLeIff s.succ m).mpr hs))
    have Q : A=B ↔ a/n=b/n := positiveQuotCodeEq n _ _
    have R := remEqIff a b n r s er es
    exact (divBalanced a b n r s er es).trans (S.trans
      ⟨fun h => ⟨Q.mp h.1,R.mp h.2⟩,fun h => ⟨Q.mpr h.1,R.mpr h.2⟩⟩)
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ext_ediv_modEq_iff
  let t ← getConstInfo ``Peanlib.SignedDiv.divext_auto_int_ext_ediv_modeq_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ext_ediv_modEq_iff"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divext_auto_int_ext_ediv_modeq_iff
  unless ax.isEmpty do throwError "Axioms in Int.ext_ediv_modEq_iff: {ax}"
  logInfo "exact zero-axiom: Int.ext_ediv_modEq_iff"
