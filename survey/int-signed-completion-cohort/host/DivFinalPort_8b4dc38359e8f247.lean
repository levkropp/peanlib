import DivFinalSupport
import DivFinalReplay_8b4dc38359e8f247
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divfinal_auto_int_ediv_of_neg_of_pos (a b:Int) : a<0 → 0<b → a/b = -((-a-1)/b+1) := by
  intro hn hp
  cases a with
  | ofNat a => exact False.elim (natCastNotNegative a hn)
  | negSucc a =>
    cases b with
    | negSucc b => exact False.elim (negSuccNotPositive b hp)
    | ofNat b =>
      cases b with
      | zero => exact False.elim (natCastNotNegative 0 hp)
      | succ b =>
        let q := a/(b+1)
        have hz : -Int.negSucc a - (1:Int) = (a:Int) := by
          change Int.subNatNat (a+1) 1 = Int.ofNat a
          have e := Int.subNatNat_of_sub_eq_zero (Peanlib.Compare.subZero (Nat.succ_le_succ (Nat.zero_le a)))
          exact e.trans (congrArg Int.ofNat (Nat.succ_sub_succ a 0))
        rw [hz]
        change Int.negSucc q = -((q:Int)+1)
        exact (eqBridge (rawNeg (natCode (q+1))) (rawNeg (rawAdd (natCode q) (natCode 1)))
          (Peanis.Analysis.Difference.neg q) (neg_correct _ (add_correct _ _ (natCode_correct q) (natCode_correct 1)))).mp
          (Replay_divfinal_auto_8b4dc38359e8f247.exportedNegative q)
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ediv_of_neg_of_pos
  let t ← getConstInfo ``Peanlib.SignedDiv.divfinal_auto_int_ediv_of_neg_of_pos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ediv_of_neg_of_pos"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divfinal_auto_int_ediv_of_neg_of_pos
  unless ax.isEmpty do throwError "Axioms in Int.ediv_of_neg_of_pos: {ax}"
  logInfo "exact zero-axiom: Int.ediv_of_neg_of_pos"
