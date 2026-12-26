import QuadraticHost
import Mathlib.NumberTheory.SumTwoSquares
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.SumTwoSquaresRootView
open Peanlib.Compare Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.ScopeListSum
abbrev RootPA (n : Nat) := NEx fun t=>CongPA n (t*t+1) 0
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
theorem normFrom (n t : Nat) (h:0<n) (e:CongPA n (t*t+1) 0) : CongPA n (t*t) (n-1) := by
  intro deny
  apply e
  intro u hu
  apply hu
  intro v hv
  cases v with
  | zero =>
    have q : (t*t+n*u)+1=0 := by
      rw [Nat.add_right_comm]
      exact hv.trans rfl
    exact Nat.noConfusion q
  | succ v =>
    apply deny u
    intro bad
    apply bad v
    apply Nat.succ.inj
    calc
      (t*t+n*u)+1 = (t*t+1)+n*u := Nat.add_right_comm _ _ _
      _ = 0+n*v.succ := hv
      _ = ((n-1)+n*v)+1 := by
        rw [Nat.zero_add,Nat.mul_succ, Nat.add_right_comm, predOne n h,Nat.add_comm n]
theorem negativeOneNoSquare0 (h : cleanSquare 0 (zneg 0 (zone 0))) : False := by
  obtain ⟨r,e⟩:=h
  cases r with
  | ofNat r => exact Int.noConfusion e
  | negSucc r => exact Int.noConfusion e
theorem rootTo (n:Nat) (h:cleanSquare n (zneg n (zone n))) : RootPA n := by
  cases n with
  | zero => exact False.elim (negativeOneNoSquare0 h)
  | succ n => cases n with
    | zero =>
      intro deny
      exact deny 0 (fun bad=>bad 0 (fun reject=>reject 1 rfl))
    | succ n =>
      let p:=n.succ.succ
      have hp : 0<p := Nat.succ_pos _
      have large : 1<p := Nat.succ_lt_succ (Nat.succ_pos _)
      have H : SquarePA p (p-1) := negOneVal p large ▸ squareToPA p hp _ h
      intro deny
      exact H (fun t e=>deny t (normCong p t hp e))
theorem rootFrom (n:Nat) (h:RootPA n) : cleanSquare n (zneg n (zone n)) := by
  cases n with
  | zero =>
    apply False.elim
    apply h
    intro t e
    have r := (nModEqIff 0 (t*t+1) 0).mp e
    rw [modZero,modZero] at r
    exact Nat.noConfusion r
  | succ n => cases n with
    | zero =>
      exact ⟨⟨0,Nat.zero_lt_succ 0⟩,rfl⟩
    | succ n =>
      let p:=n.succ.succ
      have hp : 0<p := Nat.succ_pos _
      have large : 1<p := Nat.succ_lt_succ (Nat.succ_pos _)
      apply squareFromPA p hp
      intro deny
      exact h (fun t e => deny t ((negOneVal p large).symm ▸ normFrom p t hp e))
def cleanSquarefree (n:Nat) := ∀ d:Nat,d*d∣n→factorUnit d
abbrev SFPA (n:Nat) := ∀ d:Nat,nDvd (d*d) n→d=1
theorem sfToPA {n:Nat} (h:cleanSquarefree n) : SFPA n :=
  fun d e => (factorUnitOne d).mp (h d ((nDvdIff _ _).mp e))
theorem sfNonzero {n:Nat} (h:cleanSquarefree n) : n≠0 := by
  intro z
  have d : 0*0∣n := ⟨0,z⟩
  exact Nat.noConfusion ((factorUnitOne 0).mp (h 0 d))
end Peanlib.SumTwoSquaresRootView
#print axioms Peanlib.SumTwoSquaresRootView.rootTo
#print axioms Peanlib.SumTwoSquaresRootView.rootFrom
#print axioms Peanlib.SumTwoSquaresRootView.cleanSquarefree
#print axioms Peanlib.SumTwoSquaresRootView.sfToPA
#print axioms Peanlib.SumTwoSquaresRootView.sfNonzero
