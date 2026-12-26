import CyclicSupport
import CyclicReplay
import ENatPowSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.CyclicFixedExact
open Peanlib.CyclicSupport Peanlib.ZModInt Peanlib.ZModBridge Peanlib.SignedBits Peanlib.ENatPow Peanlib.Compare
abbrev NM (m x y:Nat) : Prop := (∀ u:Nat, ((∀ v:Nat, x+m*u=y+m*v→False)→False)→False)→False
abbrev U (m x y:Nat) := nPair (nle x.succ m) (nPair (nle y.succ m) (NM m (x*y) 1))
abbrev NEx (P : Nat→Prop) := (∀ x, P x→False)→False
abbrev PowWitness (m g x:Nat) := NEx fun e=>NEx fun z=>nPair (nle e.succ 2) (nPair (PowG g e z) (NM m z x))
abbrev CGraph (m g:Nat) : Prop := nPair (U m g g) (∀ x y:Nat,U m x y→PowWitness m g x)
abbrev NCGraph (m:Nat) : Prop := ∀ g h:Nat,U m g h→NEx fun x=>nPair (U m x x) (∀ e z:Nat,nPair (PowG g e z→NM m z x→False) (PowG h e z→NM m z x→False))

theorem UIff (m x y:Nat) : U m x y ↔ x<m ∧ y<m ∧ (x*y)%m=1%m :=
  nAndIff (nltIff x m) (nAndIff (nltIff y m) (nModEqIff m (x*y) 1))

theorem unitGraph (m:Nat) (u:zunits m.succ) : U m.succ u.val.val u.inv.val := by
  apply (UIff _ _ _).mpr
  exact ⟨u.val.isLt,u.inv.isLt,congrArg Fin.val u.val_inv⟩
def unitOf (m g:Nat) (hg:g<m.succ) (h:(g*g)%m.succ=1%m.succ) : zunits m.succ :=
  let a : Fin m.succ := ⟨g,hg⟩
  let h' : zmul m.succ a a=zone m.succ := finEqCF _ _ h
  ⟨a,a,h',h'⟩

theorem natPowVal (m k:Nat) (a:zunits m.succ) : (uNatPow m.succ k a).val.val=Nat.pow a.val.val k%m.succ := zmodPowValCF splitCert m.succ k a.val (fun h=>Nat.noConfusion h)

-- Constructive bounded witness extraction from the negative PA graph statement.
theorem cyclicFromNegative (m g:Nat) (hg:g<m.succ) (hi:(g*g)%m.succ=1%m.succ) (H:(CGraph m.succ g→False)→False) : cleanCyclic m.succ := by
  let gen := unitOf m g hg hi
  refine @IsCyclic.mk (zunits m.succ) (cleanUnitPow m.succ) ⟨gen,?_⟩
  intro u
  change ∃ k:Int, uIntPow m.succ gen k=u
  cases (inferInstance : Decidable ((uNatPow m.succ 0 gen).val.val=u.val.val)) with
  | isTrue h => exact ⟨0,unitExt (finEqCF _ _ h)⟩
  | isFalse h0 =>
    cases (inferInstance : Decidable ((uNatPow m.succ 1 gen).val.val=u.val.val)) with
    | isTrue h => exact ⟨1,unitExt (finEqCF _ _ h)⟩
    | isFalse h1 =>
      exfalso
      apply H
      intro hf
      apply hf
      intro _ law
      apply law u.val.val u.inv.val (unitGraph m u)
      intro e eh
      apply eh
      intro z zh
      apply zh
      intro eBound rest
      apply rest
      intro epow emod
      have ez:z=Nat.pow g e := (powGraph g e z).mp epow
      have mo:z%m.succ=u.val.val%m.succ := (nModEqIff _ _ _).mp emod
      have ux : u.val.val%m.succ=u.val.val := smallModPACF splitCert _ _ u.val.isLt
      have hval : (uNatPow m.succ e gen).val.val=u.val.val := (natPowVal m e gen).trans ((congrArg (·%m.succ) ez.symm).trans (mo.trans ux))
      have bound : e<2 := (nltIff _ _).mp eBound
      cases e with
      | zero => exact h0 hval
      | succ e =>
        cases e with
        | zero => exact h1 hval
        | succ e => exact Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le e))) bound

theorem cyclicOne : cleanCyclic 1 :=
  cyclicFromNegative 0 0 (by decide) rfl (fun no=>CyclicPA.Replay.exportedNegative (fun f _=>no f))
theorem cyclicTwo : cleanCyclic 2 :=
  cyclicFromNegative 1 1 (by decide) rfl (fun no=>CyclicPA.Replay.exportedNegative (fun _ r=>r (fun f _=>no f)))
theorem cyclicFour : cleanCyclic 4 :=
  cyclicFromNegative 3 3 (by decide) rfl (fun no=>CyclicPA.Replay.exportedNegative (fun _ r=>r (fun _ s=>s (fun f _=>no f))))

theorem notCyclicEight : ¬ cleanCyclic 8 := by
  rintro ⟨gen,surj⟩
  apply CyclicPA.Replay.exportedNegative
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ noCyc
  have H:NCGraph 8:=noCyc
  apply H gen.val.val gen.inv.val (unitGraph 7 gen)
  intro x hx
  apply hx
  intro ux bad
  have props: x<8 ∧ x<8 ∧ (x*x)%8=1%8 := (UIff _ _ _).mp ux
  let target := unitOf 7 x props.1 props.2.2
  obtain ⟨j,eq⟩:=surj target
  change uIntPow 8 gen j=target at eq
  cases j with
  | ofNat k =>
    let z:=Nat.pow gen.val.val k
    have hpow:PowG gen.val.val k z:=powReal _ _
    have ev:(uNatPow 8 k gen).val.val=x := congrArg (fun u:zunits 8=>u.val.val) eq
    have hmod:z%8=x%8 := (natPowVal 7 k gen).symm.trans (ev.trans (smallModPACF splitCert _ _ props.1).symm)
    exact bad k z (fun h _=>h hpow ((nModEqIff _ _ _).mpr hmod))
  | negSucc k =>
    let z:=Nat.pow gen.inv.val k.succ
    have hpow:PowG gen.inv.val k.succ z:=powReal _ _
    have ev:(uNatPow 8 k.succ (swap 8 gen)).val.val=x := congrArg (fun u:zunits 8=>u.val.val) eq
    have hmod:z%8=x%8 := (natPowVal 7 k.succ (swap 8 gen)).symm.trans (ev.trans (smallModPACF splitCert _ _ props.1).symm)
    exact bad k.succ z (fun _ h=>h hpow ((nModEqIff _ _ _).mpr hmod))
end Peanlib.CyclicFixedExact
#print axioms Peanlib.CyclicFixedExact.cyclicOne
#print axioms Peanlib.CyclicFixedExact.cyclicTwo
#print axioms Peanlib.CyclicFixedExact.cyclicFour
#print axioms Peanlib.CyclicFixedExact.notCyclicEight
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (s,p) in [(``ZMod.isCyclic_units_one,``Peanlib.CyclicFixedExact.cyclicOne),(``ZMod.isCyclic_units_two,``Peanlib.CyclicFixedExact.cyclicTwo),(``ZMod.isCyclic_units_four,``Peanlib.CyclicFixedExact.cyclicFour),(``ZMod.not_isCyclic_units_eight,``Peanlib.CyclicFixedExact.notCyclicEight)] do
    let a ← getConstInfo s
    let b ← getConstInfo p
    let .ok true := Kernel.isDefEq env {} a.type b.type | throwError "source type mismatch {s}"
    unless (← collectAxioms p).isEmpty do throwError "saved proof axioms {p}"
    logInfo m!"exact zero-axiom {s}"
