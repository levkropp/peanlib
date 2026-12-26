import CyclicOddDoubleSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.CyclicCompositeSupport
open Peanlib.CyclicSupport Peanlib.CyclicFixedExact Peanlib.CyclicOddDoubleSupport Peanlib.ZModInt Peanlib.ZModBridge Peanlib.SignedBits Peanlib.ENatPow Peanlib.Compare
abbrev CP (m n:Nat) := ∀ d:Nat,nDvd d m→nDvd d n→d=1
abbrev Cert := ∀ m n:Nat,OddG m→m≠1→OddG n→n≠1→CP m n→NCGraph (m*n)
theorem notCyclicFromGraph (m:Nat) (H:NCGraph m.succ) : ¬ cleanCyclic m.succ := by
  rintro ⟨gen,surj⟩
  apply H gen.val.val gen.inv.val (unitGraph m gen)
  intro x hx
  apply hx
  intro ux bad
  have props: x<m.succ ∧ x<m.succ ∧ (x*x)%m.succ=1%m.succ := (UIff _ _ _).mp ux
  let target := unitOf m x props.1 props.2.2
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
    have ev:(uNatPow m.succ k.succ (swap m.succ gen)).val.val=x := congrArg (fun u:zunits m.succ=>u.val.val) eq
    have hmod:z%m.succ=x%m.succ := (natPowVal m k.succ (swap m.succ gen)).symm.trans (ev.trans (smallModPACF splitCert _ _ props.1).symm)
    exact bad k.succ z (fun _ h=>h hpow ((nModEqIff _ _ _).mpr hmod))
theorem oddPos {n:Nat} (h:cleanOdd n) : 0<n := by
  obtain ⟨k,e⟩:=h
  exact Eq.mp (congrArg (fun t:Nat=>0<t) e.symm) (Nat.succ_pos (2*k))
theorem oddProduct (F:Cert) (m n:Nat) (hm:cleanOdd m) (hm1:m≠1) (hn:cleanOdd n) (hn1:n≠1) (hmn:Nat.Coprime m n) : ¬ cleanCyclic (m*n) := by
  have H := F m n (oddToG _ hm) hm1 (oddToG _ hn) hn1 ((nCoprimeIff _ _).mpr hmn)
  cases E : m*n with
  | zero => exact False.elim (Nat.ne_of_gt (Nat.mul_pos (oddPos hm) (oddPos hn)) E)
  | succ k => exact notCyclicFromGraph k (Eq.mp (congrArg NCGraph E) H)
end Peanlib.CyclicCompositeSupport
#print axioms Peanlib.CyclicCompositeSupport.notCyclicFromGraph
#print axioms Peanlib.CyclicCompositeSupport.oddProduct
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let t ← getConstInfo `ZMod.not_isCyclic_units_of_mul_coprime
  let s ← getConstInfo `Peanlib.CyclicCompositeSupport.oddProduct
  let .forallE _ _ body _ := s.type | throwError "certificate binder absent"
  let .ok true := Kernel.isDefEq env {} t.type body | throwError "raw original type mismatch"
  logInfo "actual full odd coprime product noncyclicity kernel-defeq"
