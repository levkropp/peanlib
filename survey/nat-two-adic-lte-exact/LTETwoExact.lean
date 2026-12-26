import Replay
import LTEPrimeView
import Mathlib.NumberTheory.Multiplicity
namespace Peanlib.LTETwoExact
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev V := Peanlib.ValuationView.nVal
abbrev val := Peanlib.ValuationView.padicValNat
abbrev P (a n z : Nat) := nTrace (fun _ x=>x*a) n z
abbrev PowTotal := ∀ a n : Nat,nEx (nTrace (fun _ x=>x*a) n)
abbrev E (n : Nat) := nEx fun r=>n=r+r
abbrev Result (A B l f k : Nat) := nEx fun z=>nEx fun w=>nPair (A=B+z) (nPair (V 2 z w) (w.succ=f+l+k))
abbrev DiffLaw := ∀ x y d n A B l f k : Nat, x=y+d→d≠0→nDvd 2 d→¬nDvd 2 x→n≠0→E n→P x n A→P y n B→V 2 d l→V 2 (x+y) f→V 2 n k→Result A B l f k
abbrev OneLaw := ∀ x d n A l f k : Nat, x=1+d→d≠0→¬nDvd 2 x→n≠0→E n→P x n A→V 2 d l→V 2 (x+1) f→V 2 n k→Result A 1 l f k
abbrev LowerLaw := ∀ x d n A l f k : Nat, x=1+d→d≠0→¬nDvd 2 x→n≠0→E n→P x n A→V 2 d l→V 2 (x+1) f→V 2 n k→nEx fun z=>nEx fun w=>nPair (A=1+z) (nPair (V 2 z w) (nle (k+2) w))
abbrev Bundle := nPair PowTotal (nPair DiffLaw (nPair OneLaw LowerLaw))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.LTETwoExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "complete two-adic LTE formula mismatch"
  addDecl (.thmDecl {name:=`Peanlib.LTETwoExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem gapNe {x y : Nat} (h : y<x) : x-y≠0 := by
  have e := (addSub (Nat.le_of_lt h)).symm
  intro z
  exact (Nat.ne_of_gt h) (e.trans (z ▸ Nat.add_zero y))

theorem twoDiff : ∀ {x y : Nat},y<x→2∣(x-y)→¬2∣x→∀ {n : Nat},n≠0→twiceNat n→val 2 (Nat.pow x n-Nat.pow y n)+1=val 2 (x+y)+val 2 (x-y)+val 2 n := by
  intro x y hyx hxy hx n hn he
  let d := x-y
  apply Decidable.byContradiction; intro deny
  apply laws; intro total rest; apply rest; intro diff _
  apply diff x y d n (Nat.pow x n) (Nat.pow y n) (val 2 d) (val 2 (x+y)) (val 2 n)
    (addSub (Nat.le_of_lt hyx)).symm (gapNe hyx) ((nDvdIff _ _).mpr hxy) (fun h=>hx ((nDvdIff _ _).mp h)) hn ((nEvenIff _).mpr he)
    ((nPowerIff total _ _ _).mpr rfl) ((nPowerIff total _ _ _).mpr rfl)
    ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl) ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl) ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl)
  intro z hz; apply hz; intro w hw; apply hw; intro eq rest; apply rest; intro hv hEq
  have ez := readSub eq.symm; rw [ez] at hv
  have ew := (Peanlib.ValuationView.nValIff total _ _ _).mp hv
  rw [ew] at hEq
  exact deny hEq

theorem twoOne : ∀ {x n : Nat},1<x→¬2∣x→n≠0→twiceNat n→val 2 (Nat.pow x n-1)+1=val 2 (x+1)+val 2 (x-1)+val 2 n := by
  intro x n hx1 hx hn he
  let d := x-1
  apply Decidable.byContradiction; intro deny
  apply laws; intro total rest; apply rest; intro _ rest; apply rest; intro one _
  apply one x d n (Nat.pow x n) (val 2 d) (val 2 (x+1)) (val 2 n)
    (addSub (Nat.le_of_lt hx1)).symm (gapNe hx1) (fun h=>hx ((nDvdIff _ _).mp h)) hn ((nEvenIff _).mpr he)
    ((nPowerIff total _ _ _).mpr rfl) ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl) ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl) ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl)
  intro z hz; apply hz; intro w hw; apply hw; intro eq rest; apply rest; intro hv hEq
  have ez := readSub eq.symm; rw [ez] at hv
  have ew := (Peanlib.ValuationView.nValIff total _ _ _).mp hv
  rw [ew] at hEq
  exact deny hEq

theorem twoOneGe : ∀ {n x : Nat},1<x→¬2∣x→n≠0→twiceNat n→val 2 n+2≤val 2 (Nat.pow x n-1) := by
  intro n x hx1 hx hn he
  let d := x-1
  apply Decidable.byContradiction; intro deny
  apply laws; intro total rest; apply rest; intro _ rest; apply rest; intro _ low
  apply low x d n (Nat.pow x n) (val 2 d) (val 2 (x+1)) (val 2 n)
    (addSub (Nat.le_of_lt hx1)).symm (gapNe hx1) (fun h=>hx ((nDvdIff _ _).mp h)) hn ((nEvenIff _).mpr he)
    ((nPowerIff total _ _ _).mpr rfl) ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl) ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl) ((Peanlib.ValuationView.nValIff total _ _ _).mpr rfl)
  intro z hz; apply hz; intro w hw; apply hw; intro eq rest; apply rest; intro hv hLe
  have ez := readSub eq.symm; rw [ez] at hv
  have ew := (Peanlib.ValuationView.nValIff total _ _ _).mp hv
  rw [ew] at hLe
  exact deny ((nleIff _ _).mp hLe)
end Peanlib.LTETwoExact
#print axioms Peanlib.LTETwoExact.twoDiff
#print axioms Peanlib.LTETwoExact.twoOne
#print axioms Peanlib.LTETwoExact.twoOneGe
