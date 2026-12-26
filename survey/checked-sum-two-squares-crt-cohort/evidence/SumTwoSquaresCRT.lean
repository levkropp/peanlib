import Replay
import QuadraticHost
import Mathlib.NumberTheory.SumTwoSquares
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.SumTwoSquaresCRT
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
theorem exact_dvd {m n : Nat} (hd : m∣n) (hs : cleanSquare n (zneg n (zone n))) :
    cleanSquare m (zneg m (zone m)) := by
  apply rootFrom
  intro deny
  exact Replay.exportedNegative (fun l _=>l m n ((nDvdIff m n).mpr hd) (rootTo n hs) deny)
theorem exact_mul {m n : Nat} (hc : Nat.Coprime m n) (hm : cleanSquare m (zneg m (zone m)))
    (hn : cleanSquare n (zneg n (zone n))) : cleanSquare (m*n) (zneg (m*n) (zone (m*n))) := by
  apply rootFrom
  intro deny
  exact Replay.exportedNegative (fun _ l=>l m n ((nCoprimeIff m n).mpr hc) (rootTo m hm) (rootTo n hn) deny)
end Peanlib.SumTwoSquaresCRT
#print axioms Peanlib.SumTwoSquaresCRT.normFrom
#print axioms Peanlib.SumTwoSquaresCRT.negativeOneNoSquare0
#print axioms Peanlib.SumTwoSquaresCRT.rootTo
#print axioms Peanlib.SumTwoSquaresCRT.rootFrom
#print axioms Peanlib.SumTwoSquaresCRT.exact_dvd
#print axioms Peanlib.SumTwoSquaresCRT.exact_mul
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for (source,proof) in [(`ZMod.isSquare_neg_one_of_dvd,`Peanlib.SumTwoSquaresCRT.exact_dvd),(`ZMod.isSquare_neg_one_mul,`Peanlib.SumTwoSquaresCRT.exact_mul)] do
    let s ← getConstInfo source
    let t ← getConstInfo proof
    let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {source}: {s.type} vs {t.type}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "Axioms: {ax}"
    logInfo m!"exact zero-axiom: {source}"
