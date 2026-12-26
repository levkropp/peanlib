import Replay
import QuadraticHost
import Mathlib.NumberTheory.SumTwoSquares
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Peanlib.SumTwoSquaresGrid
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
theorem negOneVal (p:Nat) (hp:1<p) : (zneg p (zone p)).val=p-1 := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ n =>
    have pos:0<n.succ:=Nat.succ_pos _
    have r:1%n.succ=1:=smallMod pos hp
    change (n.succ-(1%n.succ))%n.succ=n.succ-1
    rw [r]
    exact smallMod pos (Nat.sub_lt pos (Nat.succ_pos 0))
theorem predOne (n : Nat) (h : 0<n) : n-1+1=n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => rfl
theorem normCong (n t : Nat) (h : 0<n) (e : CongPA n (t*t) (n-1)) : CongPA n (t*t+1) 0 := by
  intro deny
  apply e
  intro u hu
  apply hu
  intro v hv
  apply deny u
  intro bad
  apply bad (v+1)
  calc
    (t*t+1)+n*u = (t*t+n*u)+1 := Nat.add_right_comm _ _ _
    _ = ((n-1)+n*v)+1 := congrArg (fun m=>m+1) hv
    _ = ((n-1)+1)+n*v := Nat.add_right_comm _ _ _
    _ = n+n*v := congrArg (fun m=>m+n*v) (predOne n h)
    _ = 0+n*(v+1) := by rw [Nat.zero_add,Nat.mul_succ,Nat.add_comm n]
theorem gridRep (n t:Nat) (hp:0<n) (h:CongPA n (t*t+1) 0) : SumRep n := by
  apply repStable
  intro deny
  exact Replay.exportedNegative n t ((nleIff 1 n).mpr hp) h (fun x reject=>reject (fun y hy=>deny ⟨x,y,hy⟩))
theorem exact {n : Nat} (h : cleanSquare n (zneg n (zone n))) :
    ∃ x y : Nat, n=Nat.pow x 2+Nat.pow y 2 := by
  cases n with
  | zero => exact ⟨0,0,rfl⟩
  | succ n =>
    cases n with
    | zero => exact ⟨0,1,rfl⟩
    | succ n =>
      let p:=n.succ.succ
      have hp : 0<p := Nat.succ_pos _
      have large : 1<p := Nat.succ_lt_succ (Nat.succ_pos _)
      have H : SquarePA p (p-1) := negOneVal p large ▸ squareToPA p hp _ h
      have r : SumRep p := by
        apply repStable
        intro deny
        exact H (fun t e => deny (gridRep p t hp (normCong p t hp e)))
      obtain ⟨x,y,hr⟩:=r
      exact ⟨x,y,hr.trans (powSumEq x y).symm⟩
end Peanlib.SumTwoSquaresGrid
#print axioms Peanlib.SumTwoSquaresGrid.selfLeSq
#print axioms Peanlib.SumTwoSquaresGrid.repStable
#print axioms Peanlib.SumTwoSquaresGrid.normCong
#print axioms Peanlib.SumTwoSquaresGrid.gridRep
#print axioms Peanlib.SumTwoSquaresGrid.exact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
  let t ← getConstInfo ``Peanlib.SumTwoSquaresGrid.exact
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {s.type} vs {t.type}"
  let ax ← collectAxioms ``Peanlib.SumTwoSquaresGrid.exact
  unless ax.isEmpty do throwError "Axioms: {ax}"
  logInfo "exact zero-axiom: Nat.eq_sq_add_sq_of_isSquare_mod_neg_one"
