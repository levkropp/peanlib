import SumTwoSquaresPrimeFormal
import QuadraticHost
import Mathlib.NumberTheory.SumTwoSquares
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.SumTwoSquaresPrimeExact
open Peanlib.Compare Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.ScopeListSum
def SumRep (n : Nat) := ∃ x y : Nat, n=x*x+y*y
theorem selfLeSq (x : Nat) : x≤x*x := by
  cases x with
  | zero => exact Nat.le_refl _
  | succ x => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
theorem repStable (n : Nat) : (¬¬SumRep n) → SumRep n := by
  intro h
  let inner (x:Nat) := ∃ y, y≤n ∧ n=x*x+y*y
  let outer (x:Nat) := inner x
  let dd : Decidable (∃ x, x≤n ∧ outer x) := boundedDec outer (fun x=>boundedDec (fun y=>n=x*x+y*y) (fun _=>inferInstance) n) n
  have e : ∃ x, x≤n ∧ outer x := by
    apply @Decidable.byContradiction _ dd
    intro no
    apply h
    intro e
    obtain ⟨x,y,r⟩:=e
    have hx : x≤n:=r.symm ▸ Nat.le_trans (selfLeSq x) (Nat.le_add_right (x*x) (y*y))
    have hy : y≤n:=r.symm ▸ Nat.le_trans (selfLeSq y) (Nat.le_add_left (y*y) (x*x))
    exact no ⟨x,hx,y,hy,r⟩
  obtain ⟨x,_,y,_,hr⟩:=e
  exact ⟨x,y,hr⟩
theorem sqEq (x : Nat) : Nat.pow x 2=x*x :=
  congrArg (fun m : Nat=>m*x) (Nat.one_mul x)
theorem powSumEq (x y : Nat) : Nat.pow x 2+Nat.pow y 2=x*x+y*y :=
  (congrArg (fun m=>m+Nat.pow y 2) (sqEq x)).trans (congrArg (fun m=>x*x+m) (sqEq y))
theorem exact {p : Nat} [hp : Fact (factorPrime p)] (h : p%4≠3) :
    ∃ a b : Nat, Nat.pow a 2+Nat.pow b 2=p := by
  have r : SumRep p := by
    apply repStable
    intro deny
    exact Peanlib.SumTwoSquaresPrimeFormal.exportedNegative p (primePAFromValue _ hp.out)
      (fun c=>h ((nModEqIff 4 p 3).mp c))
      (fun a reject=>reject (fun b hr=>deny ⟨a,b,hr⟩))
  obtain ⟨a,b,hr⟩:=r
  exact ⟨a,b,(powSumEq a b).trans hr.symm⟩
end Peanlib.SumTwoSquaresPrimeExact
#print axioms Peanlib.SumTwoSquaresPrimeExact.exact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Nat.Prime.sq_add_sq
  let t ← getConstInfo ``Peanlib.SumTwoSquaresPrimeExact.exact
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {s.type} vs {t.type}"
  let ax ← collectAxioms ``Peanlib.SumTwoSquaresPrimeExact.exact
  unless ax.isEmpty do throwError "Axioms: {ax}"
  logInfo "exact zero-axiom: Nat.Prime.sq_add_sq"
