import Replay
import LTEPrimeView
import Mathlib.NumberTheory.Multiplicity
namespace Peanlib.LTEOddExact
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev V := Peanlib.ValuationView.nVal
abbrev P (a n z : Nat) := nTrace (fun _ x=>x*a) n z
abbrev Pr (p : Nat) := nPair (nle 2 p) (∀ d : Nat,nDvd d p→(d=1→False)→d=p)
abbrev O (p : Nat) := nEx fun a => p=2*a+1
abbrev PowTotal := ∀ a n : Nat,nEx (nTrace (fun _ x=>x*a) n)
abbrev Law := ∀ p x y d n A B l k : Nat, Pr p→O p→x=y+d→nDvd p d→d≠0→¬nDvd p x→n≠0→P x n A→P y n B→V p d l→V p n k→nEx fun z=>nPair (A=B+z) (V p z (l+k))
abbrev Bundle := nPair PowTotal Law
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.LTEOddExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "complete odd LTE formula mismatch"
  addDecl (.thmDecl {name:=`Peanlib.LTEOddExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
abbrev val := Peanlib.ValuationView.padicValNat

theorem oddDiff : ∀ {x y p : Nat} [hp : Fact (Peanlib.MathlibView.prime p)], oddNat p → y<x → p∣(x-y) → ¬p∣x → ∀ {n : Nat}, n≠0 → val p (Nat.pow x n-Nat.pow y n)=val p (x-y)+val p n := by
  intro x y p hp ho hyx hxy hx n hn
  let d := x-y
  have xd : x=y+d := (addSub (Nat.le_of_lt hyx)).symm
  have d0 : d≠0 := by
    intro eq
    exact (Nat.ne_of_gt hyx) (xd.trans (eq ▸ Nat.add_zero y))
  apply Decidable.byContradiction; intro deny
  apply laws; intro total law
  apply law p x y d n (Nat.pow x n) (Nat.pow y n) (val p d) (val p n)
    ((nPrimeIff p).mpr ((Peanlib.MathlibView.primeIff p).mpr hp.out)) ((nOddIff p).mpr ho) xd ((nDvdIff _ _).mpr hxy) d0
    (fun hxpa=> hx ((nDvdIff _ _).mp hxpa)) hn ((nPowerIff total _ _ _).mpr rfl) ((nPowerIff total _ _ _).mpr rfl)
    ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl) ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl)
  intro z both; apply both; intro eq hv
  have ez := readSub eq.symm
  rw [ez] at hv
  exact deny ((Peanlib.ValuationView.nValIff total _ _ _).mp hv).symm
end Peanlib.LTEOddExact
#print axioms Peanlib.LTEOddExact.oddDiff
