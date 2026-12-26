import Replay
import GraphBridge
import Mathlib.Algebra.Ring.SumsOfSquares
import Lean.Elab.Command
namespace Peanlib.NatSumSqPA
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Count (n z:Nat):=nEx fun A=>nEx fun B=>nPair (nCell A B 0 0) (nPair (∀ i u,nle i.succ n→nCell A B i u→nPair (i=i→nCell A B i.succ u.succ) ((i=i→False)→nCell A B i.succ u)) (nCell A B n z))
abbrev Total := ∀n:Nat,nEx (Count n)
abbrev Value := ∀n z:Nat,Count n z→z=n
abbrev Bundle := nPair Total Value
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
 let ty:=mkConst `Peanlib.NatSumSqPA.Bundle
 let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "sum of one-square trace PA bundle mismatch"
 addDecl (.thmDecl {name:=`Peanlib.NatSumSqPA.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem total : Total := fun n no=>certified (fun v _=>v n no)
theorem value : Value := fun n z h=>Decidable.byContradiction (fun no=>certified (fun _ v=>no (v n z h)))
def squares : Nat→Nat
 | 0=>0
 | n+1=>Nat.add (Nat.mul 1 1) (squares n)
theorem sqStep (n:Nat):squares n.succ=(squares n).succ := (Nat.add_comm 1 (squares n)).trans rfl

theorem traceValue (n z:Nat)(trace:Count n z):z=squares n := by
  apply Decidable.byContradiction;intro no
  apply trace;intro A ha;apply ha;intro B hb;apply hb;intro first rest;apply rest;intro advance last
  have atIndex (i:Nat)(hi:Nat.le i n):nCell A B i (squares i) := by
    induction i with
    | zero=>exact first
    | succ i ih=>
      rw [sqStep]
      intro reject
      apply advance i _ ((nltIff _ _).mpr hi) (ih (Nat.le_of_lt hi))
      intro yes _;exact yes rfl reject
  exact no (singleCell last (atIndex n (Nat.le_refl _)))

theorem sqEq (n:Nat):squares n=n := by
  apply Decidable.byContradiction;intro no;apply total n;intro z h
  exact no ((traceValue n z h).symm.trans (value n z h))

abbrev SumSq (n:Nat):Prop := @IsSumSq Nat ⟨Nat.mul⟩ ⟨Nat.add⟩ ⟨0⟩ n
theorem nativeSquares (n:Nat):SumSq (squares n) := by
  induction n with
  | zero=>exact IsSumSq.zero
  | succ n ih=>exact IsSumSq.sq_add 1 ih

theorem exact : ∀ n:Nat,SumSq n := fun n=>Eq.mp (congrArg SumSq (sqEq n)) (nativeSquares n)
#print axioms certified
#print axioms total
#print axioms value
#print axioms traceValue
#print axioms sqEq
#print axioms nativeSquares
#print axioms exact
end Peanlib.NatSumSqPA
