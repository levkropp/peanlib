import CyclicOddDoubleSupport
import CyclicZeroExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.CyclicFourMulSupport
open Peanlib.CyclicSupport Peanlib.CyclicFixedExact Peanlib.CyclicTwoPowSupport Peanlib.CyclicOddDoubleSupport Peanlib.ZModInt Peanlib.ZModBridge Peanlib.SignedBits Peanlib.ENatPow Peanlib.Compare
abbrev ZeroCert : Prop := (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((((n0 * n2) + (n1 * n3)) + 0) = (((n1 * n2) + (n0 * n3)) + (Nat.succ 0))) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n4 = 0) → (((n0 + 0) = (n1 + (Nat.succ 0))) → False)) → False) → False) → (((n4 = (Nat.succ 0)) → (((n0 + (Nat.succ 0)) = (n1 + 0)) → False)) → False)) → False)) → False) → False)) → False))))))))
abbrev FullGraph (m:Nat) : Prop := (nPair (m=0) ZeroCert→False)→nPair (m≠0) (CycG m)
abbrev Small (n:Nat) : Prop := (n=0→False)→n=1
abbrev Cert : Prop := ∀ n:Nat,nPair (FullGraph (4*n)→Small n) (Small n→FullGraph (4*n))
theorem cyclicGraph (m:Nat) (H:cleanCyclic m.succ) : CycG m.succ := by
  obtain ⟨gen,surj⟩ := H
  intro noG
  apply noG gen.val.val
  intro noH
  apply noH gen.inv.val
  intro no
  apply no (unitGraph m gen)
  intro x y ux
  have props := (UIff _ _ _).mp ux
  let target := targetUnit m x y ux
  obtain ⟨j,eq⟩ := surj target
  change uIntPow m.succ gen j=target at eq
  cases j with
  | ofNat k =>
    let z := Nat.pow gen.val.val k
    have hpow : PowG gen.val.val k z := powReal _ _
    have ev : (uNatPow m.succ k gen).val.val=x := congrArg (fun u:zunits m.succ=>u.val.val) eq
    have hm : NM m.succ z x := (nModEqIff _ _ _).mpr ((natPowVal m k gen).symm.trans (ev.trans (smallModPACF splitCert _ _ props.1).symm))
    intro noK
    apply noK k
    intro noZ
    apply noZ z
    intro negGen
    exact False.elim (negGen (fun f=>f hpow hm))
  | negSucc k =>
    let z := Nat.pow gen.inv.val k.succ
    have hpow : PowG gen.inv.val k.succ z := powReal _ _
    have ev : (uNatPow m.succ k.succ (swap m.succ gen)).val.val=x := congrArg (fun u:zunits m.succ=>u.val.val) eq
    have hm : NM m.succ z x := (nModEqIff _ _ _).mpr ((natPowVal m k.succ (swap m.succ gen)).symm.trans (ev.trans (smallModPACF splitCert _ _ props.1).symm))
    intro noK
    apply noK k.succ
    intro noZ
    apply noZ z
    intro _
    exact fun f=>f hpow hm
theorem fourMul (F:Cert) (n:Nat) : cleanCyclic (4*n) ↔ n=0 ∨ n=1 := by
  constructor
  · intro H
    cases Nat.decEq n 0 with
    | isTrue h => exact Or.inl h
    | isFalse h0 =>
      cases Nat.decEq n 1 with
      | isTrue h => exact Or.inr h
      | isFalse h1 =>
        exfalso
        have pPos : 0<4*n := Nat.mul_pos (Nat.succ_pos 3) (Nat.pos_of_ne_zero h0)
        cases E : 4*n with
        | zero => exact (Nat.ne_of_gt pPos) E
        | succ k =>
          have hg : CycG k.succ := cyclicGraph k (Eq.mp (congrArg cleanCyclic E) H)
          have fg : FullGraph (4*n) := fun _ f=>f (Nat.ne_of_gt pPos) (Eq.mp (congrArg CycG E.symm) hg)
          exact F n (fun f _=>h1 (f fg h0))
  · intro h
    cases h with
    | inl h => cases h; exact Peanlib.CyclicZeroExact.exact
    | inr h => cases h; exact Peanlib.CyclicFixedExact.cyclicFour
end Peanlib.CyclicFourMulSupport
#print axioms Peanlib.CyclicFourMulSupport.cyclicGraph
#print axioms Peanlib.CyclicFourMulSupport.fourMul
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let a ← getConstInfo `ZMod.isCyclic_units_four_mul_iff
  let b ← getConstInfo `Peanlib.CyclicFourMulSupport.fourMul
  let .forallE _ _ body _ := b.type | throwError "missing certificate binder"
  let .ok true := Kernel.isDefEq env {} a.type body | throwError "original type mismatch"
  logInfo "actual whole four-multiple cyclicity type kernel-defeq"
