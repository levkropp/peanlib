import CyclicFixedExact
import Lean.Util.CollectAxioms
namespace Peanlib.CyclicTwoPowSupport
open Peanlib.CyclicSupport Peanlib.CyclicFixedExact Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ENatPow Peanlib.Compare Peanlib.SignedBits
abbrev GenBad (m g h:Nat) := NEx fun x=>NEx fun y=>nPair (U m x y) (∀ k z:Nat,nPair (PowG g k z→NM m z x→False) (PowG h k z→NM m z x→False))
abbrev BadCert := ∀ n m g h:Nat,nle 3 n→PowG 2 n m→U m g h→GenBad m g h
def targetUnit (m x y:Nat) (h:U m.succ x y) : zunits m.succ :=
  let props := (UIff _ _ _).mp h
  let a : Fin m.succ := ⟨x,props.1⟩
  let b : Fin m.succ := ⟨y,props.2.1⟩
  ⟨a,b,finEqCF _ _ props.2.2,finEqCF _ _ ((congrArg (·%m.succ) (Nat.mul_comm y x)).trans props.2.2)⟩
theorem notCyclicPow (C:BadCert) (n m:Nat) (hn:3≤n) (hp:PowG 2 n m.succ) : ¬cleanCyclic m.succ := by
  rintro ⟨gen,surj⟩
  apply C n m.succ gen.val.val gen.inv.val ((nleIff _ _).mpr hn) hp (unitGraph m gen)
  intro x hx
  apply hx
  intro y hy
  apply hy
  intro ux bad
  have props := (UIff _ _ _).mp ux
  let target := targetUnit m x y ux
  obtain ⟨j,eq⟩:=surj target
  change uIntPow m.succ gen j=target at eq
  cases j with
  | ofNat k =>
    let z:=Nat.pow gen.val.val k
    have hpow:PowG gen.val.val k z:=powReal _ _
    have ev:(uNatPow m.succ k gen).val.val=x := congrArg (fun u:zunits m.succ=>u.val.val) eq
    have hmod:z%m.succ=x%m.succ := (natPowVal m k gen).symm.trans (ev.trans (smallModPACF splitCert _ _ props.1).symm)
    exact bad k z (fun h _=>h hpow ((nModEqIff _ _ _).mpr hmod))
  | negSucc k =>
    let z:=Nat.pow gen.inv.val k.succ
    have hpow:PowG gen.inv.val k.succ z:=powReal _ _
    have EQ:(uNatPow m.succ k.succ (swap m.succ gen)).val.val=x := congrArg (fun u:zunits m.succ=>u.val.val) eq
    have hmod:z%m.succ=x%m.succ := (natPowVal m k.succ (swap m.succ gen)).symm.trans (EQ.trans (smallModPACF splitCert _ _ props.1).symm)
    exact bad k.succ z (fun _ h=>h hpow ((nModEqIff _ _ _).mpr hmod))
theorem powPositive (n:Nat) : 0<Nat.pow 2 n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos 1)
theorem twoPowCF (C:BadCert) (n:Nat) : cleanCyclic (Nat.pow 2 n) ↔ n≤2 := by
  constructor
  · intro cyc
    cases Nat.decLe n 2 with
    | isTrue h => exact h
    | isFalse h =>
      have hn:3≤n:=Nat.lt_of_not_ge h
      have hp:=powReal 2 n
      cases he:Nat.pow 2 n with
      | zero => exact False.elim (Nat.ne_of_gt (powPositive n) he)
      | succ m =>
        exact False.elim (notCyclicPow C n m hn ((powGraph 2 n m.succ).mpr he.symm) (Eq.mp (congrArg cleanCyclic he) cyc))
  · intro h
    cases n with
    | zero => exact cyclicOne
    | succ n => cases n with
      | zero => exact cyclicTwo
      | succ n => cases n with
        | zero => exact cyclicFour
        | succ n => exact False.elim (Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))
end Peanlib.CyclicTwoPowSupport
#print axioms Peanlib.CyclicTwoPowSupport.notCyclicPow
#print axioms Peanlib.CyclicTwoPowSupport.twoPowCF
