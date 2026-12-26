import Replay
import LTEPrimeView
import Mathlib.NumberTheory.Multiplicity
namespace Peanlib.LTEAddExact
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev V := Peanlib.ValuationView.nVal
abbrev P (a n z : Nat) := nTrace (fun _ x=>x*a) n z
abbrev Pr (p : Nat) := nPair (nle 2 p) (∀ d : Nat,nDvd d p→(d=1→False)→d=p)
abbrev O (p : Nat) := nEx fun a => p=2*a+1
abbrev PowTotal := ∀ a n : Nat,nEx (nTrace (fun _ x=>x*a) n)
abbrev Law := ∀ p x y n A B l f : Nat, Pr p→O p→nDvd p (x+y)→¬nDvd p x→O n→P x n A→P y n B→V p (x+y) l→V p n f→V p (A+B) (l+f)
abbrev Bundle := nPair PowTotal Law
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.LTEAddExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "complete odd sum LTE formula mismatch"
  addDecl (.thmDecl {name:=`Peanlib.LTEAddExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
abbrev val := Peanlib.ValuationView.padicValNat

theorem oddAdd : ∀ {x y p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)], oddNat p → p∣(x+y) → ¬p∣x → ∀ {n : Nat}, oddNat n → val p (Nat.pow x n+Nat.pow y n)=val p (x+y)+val p n := by
  intro x y p hp ho hxy hx n hn
  apply Decidable.byContradiction; intro deny
  apply laws; intro total law
  have h := law p x y n (Nat.pow x n) (Nat.pow y n) (val p (x+y)) (val p n)
    ((nPrimeIff p).mpr ((Peanlib.MathlibView.primeIff p).mpr hp.out)) ((nOddIff p).mpr ho) ((nDvdIff _ _).mpr hxy)
    (fun hxpa=> hx ((nDvdIff _ _).mp hxpa)) ((nOddIff n).mpr hn) ((nPowerIff total _ _ _).mpr rfl) ((nPowerIff total _ _ _).mpr rfl)
    ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl) ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl)
  exact deny ((Peanlib.ValuationView.nValIff total _ _ _).mp h).symm
end Peanlib.LTEAddExact
#print axioms Peanlib.LTEAddExact.oddAdd
