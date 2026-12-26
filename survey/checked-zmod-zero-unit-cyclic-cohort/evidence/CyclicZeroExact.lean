import CyclicSupport
import CyclicZeroReplay
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.CyclicZeroExact
open Peanlib.CyclicSupport Peanlib.ZModInt Peanlib.SignedEncoding Peanlib.Compare

theorem exact : cleanCyclic 0 := by
  let gen:zunits 0 := ⟨Int.negSucc 0,Int.negSucc 0,rfl,rfl⟩
  refine @IsCyclic.mk (zunits 0) (cleanUnitPow 0) ⟨gen,?_⟩
  intro u
  change ∃ k:Int, uIntPow 0 gen k=u
  let a : Int := u.val
  cases (inferInstance : Decidable (a=Int.ofNat 1)) with
  | isTrue h => exact ⟨0,unitExt (show (uIntPow 0 gen 0).val=u.val from h.symm)⟩
  | isFalse no1 =>
    cases (inferInstance : Decidable (a=Int.negSucc 0)) with
    | isTrue h => exact ⟨1,unitExt (show (uIntPow 0 gen 1).val=u.val from h.symm)⟩
    | isFalse nom =>
      exfalso
      let X:=encode u.val;let Y:=encode u.inv
      have e:decode (rawMul X Y)=decode ⟨1,0⟩ := (mul_correct _ _ (decode_encode u.val) (decode_encode u.inv)).trans (u.val_inv.trans (Peanis.Analysis.Difference.pos 1).symm)
      have h:=CyclicZeroPA.Replay.exportedNegative X.pos X.neg Y.pos Y.neg (encode_normal u.val) (encode_normal u.inv) ((eqv_iff _ _).mpr e)
      apply h
      intro k hk
      apply hk
      intro _ disj
      have bad : ((k=0→Eqv X ⟨1,0⟩→False)→False)→False := fun hh=>hh (fun _ q=>no1 ((decode_encode u.val).symm.trans (((eqv_iff X ⟨1,0⟩).mp q).trans (Peanis.Analysis.Difference.pos 1))))
      exact disj bad (fun _ q=>nom ((decode_encode u.val).symm.trans (((eqv_iff X ⟨0,1⟩).mp q).trans (Peanis.Analysis.Difference.neg 0))))
end Peanlib.CyclicZeroExact
#print axioms Peanlib.CyclicZeroExact.exact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let a ← getConstInfo ``ZMod.isCyclic_units_zero
  let b ← getConstInfo ``Peanlib.CyclicZeroExact.exact
  let .ok true := Kernel.isDefEq (← getEnv) {} a.type b.type | throwError "actual source type mismatch"
  unless (← collectAxioms ``Peanlib.CyclicZeroExact.exact).isEmpty do throwError "saved proof axioms"
  logInfo "exact zero-axiom ZMod.isCyclic_units_zero"
