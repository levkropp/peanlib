import Replay
import PrimeNthNative
import Lean.Elab.Command
namespace Peanlib.PrimeLimitSemantic
open Peanlib.Compare Peanlib.PrimeNthNative
open Filter
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Below := ∀ k:Nat, nEx fun N=>∀ n x:Nat,nle N n→B n x→nle k x
abbrev Inclusive := ∀ k:Nat,nEx fun N=>∀ n x:Nat,nle N n→B n.succ x→nle k x
abbrev Bundle := nPair PrimeCountTotal (nPair Below Inclusive)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.PrimeLimitSemantic.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "prime limit PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PrimeLimitSemantic.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem total : PrimeCountTotal := fun n no=>laws (fun t _=>t n no)
theorem codedBelowTarget : Below := fun k no=>laws (fun _ r=>r (fun b _=>b k no))
theorem codedInclusiveTarget : Inclusive := fun k no=>laws (fun _ r=>r (fun _ b=>b k no))

abbrev RawEq := ∀ n : Nat, Nat.primeCounting' n=Peanlib.PrimeCountingView.countBelow n
theorem cleanRefl : ∀ n : Nat,Peanlib.PrimeCountingView.countBelow n=Peanlib.PrimeCountingView.countBelow n := fun _=>rfl
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo h) := env.find? `Peanlib.PrimeLimitSemantic.cleanRefl | throwError "missing clean reflexivity"
  let t:=mkConst `Peanlib.PrimeLimitSemantic.RawEq
  let .ok true := Kernel.isDefEq env {} h.type t | throwError "raw prime count representation mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PrimeLimitSemantic.rawCleanEq,levelParams:=[], type:=t,value:=mkConst `Peanlib.PrimeLimitSemantic.cleanRefl})

theorem actualCountEq (n:Nat) : Nat.primeCounting' n=countBelow n :=
  (rawCleanEq n).trans (Peanlib.PrimeCountingView.countBelowEq n)
theorem countGraph (n:Nat) : B n (Nat.primeCounting' n) :=
  (nPrimeBelowIff total n _).mpr (actualCountEq n)
theorem rawCountValue {n x:Nat} (b:B n x) : x=Nat.primeCounting' n :=
  ((nPrimeBelowIff total n x).mp b).trans (actualCountEq n).symm

abbrev RawBelow := Tendsto Nat.primeCounting' atTop atTop
abbrev RawInclusive := Tendsto Nat.primeCounting atTop atTop

theorem rawBelowToCoded (h : RawBelow) : Below := by
  intro k reject
  obtain ⟨N,hn⟩ := Filter.tendsto_atTop_atTop.mp h k
  apply reject N
  intro n x hnle hb
  exact (nleIff k x).mpr ((rawCountValue hb).symm ▸ hn n ((nleIff _ _).mp hnle))

theorem codedBelowToRaw (h : Below) : RawBelow := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro k
  apply Classical.byContradiction; intro deny
  apply h k; intro N bound
  apply deny
  refine ⟨N,?_⟩
  intro n hn
  exact (nleIff _ _).mp (bound n _ ((nleIff _ _).mpr hn) (countGraph n))

theorem rawInclusiveToCoded (h : RawInclusive) : Inclusive := by
  intro k reject
  obtain ⟨N,hn⟩ := Filter.tendsto_atTop_atTop.mp h k
  apply reject N
  intro n x hnle hb
  have hr : k≤Nat.primeCounting' n.succ := hn n ((nleIff _ _).mp hnle)
  exact (nleIff k x).mpr ((rawCountValue hb).symm ▸ hr)

theorem codedInclusiveToRaw (h : Inclusive) : RawInclusive := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro k
  apply Classical.byContradiction; intro deny
  apply h k; intro N bound
  apply deny
  refine ⟨N,?_⟩
  intro n hn
  change k≤Nat.primeCounting' n.succ
  exact (nleIff _ _).mp (bound n _ ((nleIff _ _).mpr hn) (countGraph n.succ))

theorem semanticBelow : RawBelow↔Below := ⟨rawBelowToCoded,codedBelowToRaw⟩
theorem semanticInclusive : RawInclusive↔Inclusive := ⟨rawInclusiveToCoded,codedInclusiveToRaw⟩
end Peanlib.PrimeLimitSemantic
#print axioms Peanlib.PrimeLimitSemantic.semanticBelow
#print axioms Peanlib.PrimeLimitSemantic.semanticInclusive
#print axioms Peanlib.PrimeLimitSemantic.codedBelowTarget
#print axioms Peanlib.PrimeLimitSemantic.codedInclusiveTarget